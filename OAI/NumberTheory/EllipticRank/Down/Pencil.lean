-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.HX.Leak
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {V U : C.Obj}
variable {I : NSA.Obj.{0}} [G.Small I]

namespace Obj.Sub

def meetOn (Y : I → V.Sub) (s : IPred I) : V.Sub :=
  ⋀ₕ i, (if i ∈ s then Y i else ⊤)

lemma legal_meetOn : Legal (@meetOn G κ C) := by unfold meetOn; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                                   (Plot.app (Plot.app (legal_meet J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                   (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 i)))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                   (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_fun fun J_5 r_4 x_5 a => plot_ite (Plot.app
  (legal_truth J_5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5)
  (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (legal_auto (fixed Prop) J_5)) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)) (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›) (Plot.app (legal_top J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5)
  (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))))

lemma meetOn_le (Y : I → V.Sub) {s : IPred I} {i} (hi : i ∈ s) :
    meetOn Y s ≤ Y i := by
  unfold meetOn
  exact (meet_le _ i).trans (by simp [hi])

lemma le_meetOn {Y : I → V.Sub} {s : IPred I} {X : V.Sub}
    (h : ∀ i ∈ s, X ≤ Y i) (ly : Legal Y) : X ≤ meetOn Y s :=
  le_meet (hU := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›) (legal_auto ⊤ J)) fun i => by split; exact h i ‹_›; exact le_top


lemma meetOn_plus (Y : I → V.Sub) (i : I) (s : IPred I) (ly : Legal Y) :
    meetOn Y (IPred.plus i s) = Y i ⊓ meetOn Y s := by
  apply le_antisymm
  · exact le_inf (meetOn_le Y (by simp))
      (le_meetOn (ly := by exact fun I => ly I) fun j hj => meetOn_le Y (by simp [hj]))
  · refine le_meetOn (ly := by exact fun I => ly I) fun j hj => ?_
    rcases IPred.mem_plus.mp hj with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (meetOn_le Y h)

lemma meetOn_mem {Y : I → V.Sub} {s : IPred I} {x : V.El ⊤}
    (h : ∀ i ∈ s, x ∈ₕ Y i) (ly : Legal Y) :
    x ∈ₕ meetOn Y s := by
  rw [meetOn, mem_meet (hU := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›) (legal_auto ⊤ J))]
  intro i
  split
  · exact h i ‹_›
  · simp

@[simp] lemma meetOn_full (Y : I → V.Sub) : meetOn Y IPred.fullP = meet Y := by
  simp [meetOn]

@[simp] lemma meetOn_empty (Y : I → V.Sub) : meetOn Y IPred.emptyP = ⊤ := by
  simp [meetOn]

end Obj.Sub

namespace Pencil


variable [Nonempty I]

/-- Abstract insertion bound. -/
lemma insert (X : U.Sub) (Y : I → U.Sub) (r : G.R)
    (h : ∀ (s : IPred I) (i : I), i ∉ s → (∃ j, j ∈ s) →
      r + (Y i ⊓ Sub.meetOn Y s).leak X ≤ (Y i).leak X + (Sub.meetOn Y s).leak X)
    (ly : Legal Y) :
    (G.res (hcard I)-1) * r + (Sub.meet Y).leak X ≤ Scale.sum (fun i => (Y i).leak X) := by
  let pot (s : IPred I) := if ∃ j, j ∈ s then (Sub.meetOn Y s).leak X else r
  have z (s : IPred I) (i : I) (hi : i ∉ s) :
      pot (IPred.plus i s) ≤ pot s + ((Y i).leak X - r) := by
    unfold pot; rw [if_pos ⟨i,by simp⟩, Sub.meetOn_plus (ly := by exact fun I => ly I) Y]
    split
    · linarith only [h s i hi ‹_›]
    · rw [add_sub_cancel]
      exact Sub.leak_mono_left inf_le_left X
  have t := ipred_le_sum (hμ := by exact fun I_1 => plot_fun fun J r_1 x a => plot_ite (plot_internal_exists (legal_auto I J) (plot_fun fun J_1 r x_1 a => Plot.app (legal_truth J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1)
                                     (legal_auto I J_1)) (legal_auto (fixed Prop) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.app (Plot.app
                                     (Sub.legal_leak J) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meetOn J) (legal_auto U J)) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (ly J)) ‹Plot x›))
                                     (legal_auto X J)) (legal_auto r J)) (hf := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto U J))
                                                                                     (Plot.app (ly J) ‹Plot x›)) (legal_auto X J))) (legal_auto r J)) pot (fun i => (Y i).leak X - r) z
  rw [Scale.sum_sub, Scale.sum_const] at t
  · simp only [pot,IPred.mem_fullP,IPred.mem_emptyP,Sub.meetOn_full,
      exists_const,if_true,if_false] at t
    linarith only [t]
  exacts [fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto U J)) (Plot.app (ly J) ‹Plot x›)) (legal_auto X J), fun I_1 => plot_fun fun J r_1 x a => legal_auto r J]


variable (S : V.Sub) (X : U.Sub)

omit [Nonempty I] in
private lemma sup_leak (Y : U.Sub) : (Y ⊔ X).leak X = Y.leak X := by
  rw [Sub.sup_leak, sup_idem, Sub.leak_self, add_zero]

/-- Test pencils by a budget witness on each prefix. No legality of witnesses needed.
`T` is the target; `P` is the family of samples. -/
lemma prefixBound (T : V ⟶ₕ U) (P : I → (V ⟶ₕ U)) (n : G.R)
    (h : ∀ (s : IPred I) (i : I), i ∉ s → (∃ j, j ∈ s) →
      let W := Sub.meetOn (fun j => (P j).image S ⊔ X) s
      ∃ Z : U.Sub, Z.leak W ≤ n ∧
        ∀ x : V.El ⊤, x ∈ₕ S → P i x ∈ₕ W → T x ∈ₕ Z)
    (lp : Legal P) :
    (G.res (hcard I)-1) * ((T.image S).leak X - n) +
      (⋀ₕ i, ((P i).image S ⊔ X)).leak X ≤
    Scale.sum (fun i => ((P i).image S).leak X) := by
  let Y (i : I) := (P i).image S ⊔ X
  suffices (G.res (hcard I)-1) * ((T.image S).leak X - n) +
      (Sub.meet Y).leak X ≤ Scale.sum (fun i => (Y i).leak X) by
    simpa only [Y, sup_leak] using this

  refine insert (ly := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto U J)) (Plot.app
                            (lp J) ‹Plot x›)) (legal_auto S J))) (legal_auto X J)) X Y _ ?_
  intro s i hi hs
  let W := Sub.meetOn Y s
  obtain ⟨Z, nz, win⟩ := h s i hi hs
  change Z.leak W ≤ n at nz
  have b : (T.image S).leak Z ≤ (Y i).leak W :=
    Sub.leak_le S T (P i) le_rfl le_sup_left win
  have a := (Y i).leak_inf W X
  have xw : X ≤ W := Sub.le_meetOn (ly := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J))
                                               (legal_auto U J)) (Plot.app (lp J) ‹Plot x›)) (legal_auto S J))) (legal_auto X J)) fun _ _ => le_sup_right
  rw [inf_eq_right.mpr xw] at a
  linarith only [nz, b, a, (T.image S).leak_triangle Z X, Z.leak_triangle W X]


omit [Nonempty I] in
/-- If differences control a direction, it lands in every prefix. -/
lemma direction (B : V ⟶ₕ U) (P : I → (V ⟶ₕ U))
    (diff : ∀ i j, i ≠ j → ∃ z : U ⟶ₕ U,
      P i - P j = z.comp B ∧
      z.preimage ((P j).image S ⊔ X) ≤ (P j).image S ⊔ X)
    (s : IPred I) (i : I) (hi : i ∉ s)
    (x : V.El ⊤) (hx : x ∈ₕ S)
    (hp : P i x ∈ₕ Sub.meetOn (fun j => (P j).image S ⊔ X) s)
    (lp : Legal P) :
    B x ∈ₕ Sub.meetOn (fun j => (P j).image S ⊔ X) s := by
  refine Sub.meetOn_mem (ly := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto U J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto U J))
                                    (Plot.app (lp J) ‹Plot x›)) (legal_auto S J))) (legal_auto X J)) fun j hj => ?_
  obtain ⟨z,e,c⟩ := diff i j (by rintro rfl; contradiction)
  apply c
  rw [Hom.mem_preimage, ← Hom.comp_apply, ← e, Hom.sub_apply]
  exact Sub.sub_mem _ (Sub.meetOn_le _ hj hp)
    ((show (P j).image S ≤ (P j).image S ⊔ X from le_sup_left) (Hom.mem_image.mpr ⟨x,hx,rfl⟩))


lemma leading (B : V ⟶ₕ U) (P : I → (V ⟶ₕ U))
    (diff : ∀ i j, i ≠ j → ∃ z : U ⟶ₕ U,
      P i - P j = z.comp B ∧
      z.preimage ((P j).image S ⊔ X) ≤ (P j).image S ⊔ X)
    (lp : Legal P) :
    (G.res (hcard I)-1) * (B.image S).leak X ≤
    Scale.sum (fun i => ((P i).image S).leak X) := by
  have h := prefixBound (lp := by exact fun I => lp I) S X B P 0
    (fun s i hi _ => ⟨_, (Sub.leak_self _).le, fun x hx hp =>
      direction (lp := by exact fun I => lp I) S X B P diff s i hi x hx hp⟩)
  rw [sub_zero] at h
  exact le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _)) h


omit [G.Small I] [Nonempty I] in
lemma diff_affine (A B : V ⟶ₕ U) (t : I → (U ⟶ₕ U))
    (P : I → (V ⟶ₕ U)) (eq : ∀ i, P i = A + (t i).comp B)
    (stable : ∀ i W, (t i).image W ≤ W)
    (inj : ∀ i j, i ≠ j → (t i - t j).Injective) :
    ∀ i j, i ≠ j → ∃ z : U ⟶ₕ U,
      P i - P j = z.comp B ∧
      z.preimage ((P j).image S ⊔ X) ≤ (P j).image S ⊔ X := by
  intro i j d
  refine ⟨t i - t j, ?_, ?_⟩
  · rw [eq, eq, add_sub_add_left_eq_sub]
    ext; simp
  · generalize ((P j).image S ⊔ X) = W
    have m (k) := Hom.image_le.mp (stable k W)
    have e : (t i - t j).image W = W := by
      apply Sub.eq_of_le_of_dim_ge _ ((inj i j d).dim_image W).ge
      rw [Hom.image_le]
      intro s x hx
      rw [Hom.mem_preimage, Hom.sub_apply]
      exact W.sub_mem (Hom.mem_preimage.mp (m i hx)) (Hom.mem_preimage.mp (m j hx))
    exact le_of_eq (calc
      _ = (t i - t j).preimage ((t i - t j).image W) := by rw [e]
      _ = _ := (inj i j d).preimage_image W)


lemma eval (A B : V ⟶ₕ U) (t : I → (U ⟶ₕ U))
    (stable : ∀ i W, (t i).image W ≤ W)
    (inj : ∀ i j, i ≠ j → (t i - t j).Injective)
    (P : I → (V ⟶ₕ U)) (eq : ∀ i, P i = A + (t i).comp B)
    (z : U ⟶ₕ U) (n : G.R)
    (noise : ∀ s : IPred I, (∃ j, j ∈ s) →
      let W := Sub.meetOn (fun j => (P j).image S ⊔ X) s
      (z.image W).leak W ≤ n)
    (lp : Legal P) :
    (G.res (hcard I)-1) * (((A + z.comp B).image S).leak X - n) ≤
    Scale.sum (fun i => ((P i).image S).leak X) := by
  refine le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _))
    (prefixBound (lp := by exact fun I => lp I) S X _ P n ?_)
  intro s i hi hs W
  refine ⟨z.image W ⊔ W, (sup_leak W _).le.trans (noise s hs), ?_⟩
  intro x hx hp
  have b : B x ∈ₕ W := direction (lp := by exact fun I => lp I) S X B P
    (diff_affine S X A B t P eq stable inj) s i hi x hx hp
  have tb := stable i W (Hom.mem_image.mpr ⟨_,b,rfl⟩)
  rw [eq,Hom.add_apply,Hom.comp_apply] at hp
  rw [Hom.add_apply, Hom.comp_apply, add_comm, Sub.mem_sup]
  exact ⟨_, Hom.mem_image.mpr ⟨_,b,rfl⟩,_,by simpa using W.sub_mem hp tb,rfl⟩


omit [Nonempty I] in
/-- A simple (not sharp) way of paying for noise in `eval`. -/
lemma roughNoise (P : I → (V ⟶ₕ U)) (z : U ⟶ₕ U) (w : V ⟶ₕ V)
    (comm : ∀ i, z.comp (P i) = (P i).comp w)
    (s : IPred I) (lp : Legal P) :
    let W := Sub.meetOn (fun j => (P j).image S ⊔ X) s
    (z.image W).leak W ≤ G.res (hcard I) * ((w.image S).leak S + (z.image X).leak X) := by
  intro W
  rw [← Scale.sum_const]
  unfold W Sub.meetOn
  refine (Sub.leak_meet (hU := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto U J)) (Plot.app (Plot.app
                                    (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto U J)) (Plot.app (lp J) ‹Plot x›)) (legal_auto S J))) (legal_auto X J)) (legal_auto ⊤ J)) _ _).trans ?_
  refine Scale.sum_mono (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto U J)) (legal_auto (Hom.image z (⋀ₕ (i : NSA.Obj.El I), if i ∈ s then (fun j => Hom.image
                              (P j) S ⊔ X) i else ⊤)) J)) (plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto U J)) (Plot.app (Plot.app (Plot.app
    (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto U J)) (Plot.app (lp J) ‹Plot x›)) (legal_auto S J))) (legal_auto X J)) (legal_auto ⊤ J)))
    (by exact fun I_1 => plot_fun fun J r x a => legal_auto (Sub.leak (Hom.image w S) S + Sub.leak (Hom.image z X) X) J) fun i => ?_
  split
  · rename_i hi
    refine (Sub.leak_mono_left (z.image_mono
      (show W ≤ (P i).image S ⊔ X from Sub.meetOn_le _ hi)) _).trans ?_
    rw [Hom.image_sup, ← Hom.image_comp, comm, Hom.image_comp]
    exact (Sub.leak_sup_le ..).trans (add_le_add_left ((P i).leak_image_le ..) _)
  · rw [Sub.leak_top]
    exact add_nonneg (Sub.leak_nonneg _ _) (Sub.leak_nonneg _ _)

end Pencil

end OAI.NumberTheory.RankCircuits.HX
