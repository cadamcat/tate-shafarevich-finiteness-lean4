-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.PanelBar
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat

/-!
# Projection as a functor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Panels
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj RC
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ}
variable {I : Type} (P : Panels H I) (i : I)
variable {X Y Z : H.Obj}

abbrev part (X : H.Obj) := (P.proj i X).image ⊤
abbrev mask (X : H.Obj) := (P.part i X).obj

theorem mem_part {s} (x : X.El s) : x ∈ₕ P.part i X ↔ P.proj i X x = x := by
  simp only [part,mem_image,Sub.mem_top,true_and]

theorem maps (f : X ⟶ₕ Y) : f.image (P.part i X) ≤ P.part i Y := by
  intro _ y h
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp h
  rw [mem_part, P.natural_apply, (P.mem_part i x).mp hx]

def map (f : X ⟶ₕ Y) : P.mask i X ⟶ₕ P.mask i Y := f.subMap _ _ (P.maps i f)

abbrev inc (X : H.Obj) := (P.part i X).inc

theorem inc_map {s} (f : X ⟶ₕ Y) (x : (P.mask i X).El s) :
    P.inc i Y (P.map i f x) = f (P.inc i X x) := by
  exact Hom.inc_subMap ..

theorem map_id : P.map i (Hom.id X) = Hom.id (P.mask i X) := by
  ext
  apply (P.part i X).inc_injective
  rw [P.inc_map,Hom.id_apply,Hom.id_apply]

theorem map_add (f g : X ⟶ₕ Y) : P.map i (f+g) = P.map i f + P.map i g := by
  ext
  apply (P.part i Y).inc_injective
  rw [P.inc_map,Hom.add_apply,Hom.add_apply,Hom.apply_add,P.inc_map,P.inc_map]

theorem map_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    P.map i (g.comp f) = (P.map i g).comp (P.map i f) := by
  ext
  apply (P.part i Z).inc_injective
  rw [P.inc_map,Hom.comp_apply,Hom.comp_apply,P.inc_map,P.inc_map]

theorem map_proj : P.map i (P.proj i X) = Hom.id (P.mask i X) := by
  ext
  apply (P.part i X).inc_injective
  rw [P.inc_map,Hom.id_apply]
  exact (P.mem_part i _).mp (Sub.inc_mem ..)

def shade (U : X.Sub) : (P.mask i X).Sub := (P.inc i X).preimage U

theorem inc_shade (U : X.Sub) :
    (P.inc i X).image (P.shade i U) = (P.proj i X).image U := by
  rw [shade,Hom.image_preimage,inc,Sub.inc_range]
  ext
  simp only [Sub.mem_inf, Sub.mem_top, mem_image]
  tauto

private theorem inj_image : Function.Injective (P.inc i X).image :=
  Function.LeftInverse.injective (g:=(P.inc i X).preimage)
    (P.part i X).inc_injective.preimage_image

theorem shade_inf (U V : X.Sub) :
    P.shade i (U ⊓ V) = P.shade i U ⊓ P.shade i V := Hom.preimage_inf ..

theorem shade_top : P.shade i (⊤ : X.Sub) = ⊤ :=
  (P.inc i X).preimage_top

theorem shade_sup (U V : X.Sub) :
    P.shade i (U ⊔ V) = P.shade i U ⊔ P.shade i V := by
  apply P.inj_image i
  simp only [Hom.image_sup,inc_shade]

theorem shade_preimage (f : X ⟶ₕ Y) (V : Y.Sub) :
    P.shade i (f.preimage V) = (P.map i f).preimage (P.shade i V) := by
  ext
  erw [shade,shade,Hom.mem_preimage, Hom.mem_preimage,Hom.mem_preimage,Hom.mem_preimage,inc_map]

theorem shade_image (f : X ⟶ₕ Y) (U : X.Sub) :
    P.shade i (f.image U) = (P.map i f).image (P.shade i U) := by
  apply P.inj_image i
  have e : (P.inc i Y).comp (P.map i f) = f.comp (P.inc i X) := by
    ext x
    exact (Hom.comp_apply (P.inc i Y) (P.map i f) x).trans <|
      (P.inc_map i f x).trans (Hom.comp_apply f (P.inc i X) x).symm
  rw [inc_shade, ← Hom.image_comp,P.natural, ← Hom.image_comp, e, Hom.image_comp,
    Hom.image_comp,inc_shade]

theorem leak_shade (U V : X.Sub) :
    (P.shade i U).leak (P.shade i V) =
      ((P.proj i X).image U).leak ((P.proj i X).image V) := by
  rw [← P.inc_shade, ← P.inc_shade]
  exact ((P.part i X).inc_injective.leak_image ..).symm

variable [H.Rolls]

theorem shade_roll (U : X.Sub) (d : G.R) :
    P.shade i (U.roll d) = (P.shade i U).roll d := by
  apply P.inj_image i
  simp only [Hom.image_roll,inc_shade]

theorem brief_shade {U : X.Sub} (k : Brief U) : Brief (P.shade i U) :=
  k.preimage _

theorem bar_mask {B : G.R} (b : 0 < B) (h : Bar B X) :
    Bar B (P.mask i X) := by
  obtain ⟨m,hf,hb⟩ := h
  have k : (P.part i X).Free B ((P.part i X).dim / B) :=
    P.free_image i hf (by rw [mul_div_cancel₀ _ b.ne'])
  refine ⟨_, Sub.free_obj.mpr k,?_⟩
  have le : (P.part i X).dim / B ≤ m := by
    rw [div_le_iff₀ b,mul_comm, ← hf.dim]
    exact Sub.dim_le _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Sub.dim (part P i X) / B
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Op.sub q5 q2 m
   let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => m) fun h => q10) }
   have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 m) le
   have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
   let q19 := Tropic.Step.two q5
   have q27 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q29 := fun (q1 : ¬Grow 2 q2 1) => have q20 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (Sub.Free.mass_nonneg k b) q17 :); (Tropic.Step.cmp_z q5 q19 q2 q6 q1 q18 :) :); have q22 := (fun
     (q9 : ¬Tropic.Promo q5 true q2 m) => have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 m 7 rfl rfl) q9 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q12
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) m _
     (@Tropic.spot_intro q5 _ 2 m 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 m))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q22) :); have q24 := (Tropic.Step.cmp_link _ q19 _ _ q23 (Tropic.Step.cmp_z q5 q19 q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q11 2 m 7 rfl rfl) _ _
     (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) hb q24 (Tropic.Mag.rootMark q5 q19) :); have q26 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 m 7 rfl rfl) q23
     (Tropic.Step.cmp_z q5 q19 q2 q6 q1) (Tropic.Mag.rootMark q5 q19) :); have q28 := (Tropic.Mag.forceOut _ _ _ q19 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _
     (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
   exact Classical.byContradiction q29)

end OAI.NumberTheory.ShaFiniteness.Panels
