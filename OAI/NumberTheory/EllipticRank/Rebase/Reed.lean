-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Radial
public import OAI.NumberTheory.EllipticRank.Rebase.Knot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

variable {G : Scale} {κ : Sig G} {C : HX G κ}

/-- Radial restriction family with a coherent subfamily. -/
structure Reed (s : Slot) {X : Slot → C.Obj}
    (r : ∀ t, X s ⟶ₕ X t) (p : ∀ t, RadialView (X t))
    (u : ∀ t, (X t).Sub) (m : G.R) : Prop where
  mod : s.Mod G
  radial {t} : t.Carve s → (p t).On t.a t.b
  comm {t} : t.Carve s → ∀ x, (r t).comp (p s x) = (p t x).comp (r t)
  surj {t} : t.Carve s → (r t).Surjective
  rank {t} : t.Carve s → ((p s).slice t.a t.b).rank = (X t).dim
  preserves {t} : t.Carve s → (r t).image (u s) ≤ u t
  dim {t} : t.Carve s → (u t).dim = m * G.res t.mu

namespace Reed
variable {s : Slot} {X : Slot → C.Obj}
    {r : ∀ t, X s ⟶ₕ X t} {p : ∀ t, RadialView (X t)}
    {u : ∀ t, (X t).Sub} {m : G.R}
    (h : Reed s r p u m)
include h

theorem base : (p s).On s.a s.b := h.radial (.refl _)

-- Kernel argument as Rectangle.ResSlice.
theorem ker {t : Slot} (ht : t.Carve s) : (r t).ker = ((p s).slice t.a t.b).ker := by
  symm
  apply Sub.eq_of_le_of_dim_ge
  · intro _ x i
    rw [Hom.mem_ker] at i ⊢
    have a := Hom.congr (h.comm ht t.a) x
    have b := Hom.congr (h.comm ht t.b) x
    rw [(h.radial ht).left,Hom.comp_apply,Hom.comp_apply,Hom.zero_apply] at a
    rw [(h.radial ht).right,Hom.comp_apply,Hom.comp_apply,Hom.id_apply] at b
    simpa [RadialView.slice,a,b] using congrArg (fun x => r t x) i
  · have e : ((p s).slice t.a t.b).range.dim = (r t).range.dim :=
      (h.rank ht).trans (h.surj ht).rank.symm
    linarith [(r t).dim_ker_add_range, ((p s).slice t.a t.b).dim_ker_add_range]

theorem dim_image {t : Slot} (ht : t.Carve s) :
    ((r t).image (u s)).dim = (((p s).slice t.a t.b).image (u s)).dim := by
  have d := (r t).dim_inf_ker_add_image (u s)
  rw [h.ker ht] at d
  exact add_left_cancel (d.trans (((p s).slice t.a t.b).dim_inf_ker_add_image (u s)).symm)

theorem bound {x y} (c : s.Cell x y) :
    (((p s).slice x y).image (u s)).dim ≤ m * G.res (s.muOn x y) := by
  rcases c.2.1.eq_or_lt with rfl|l
  · rw [s.muOn_self,Scale.res_zero,mul_zero,RadialView.slice,sub_self]
    apply le_trans _ (show (⊥ : (X s).Sub).dim ≤ 0 by rw [Sub.dim_bot])
    apply Sub.dim_mono
    rw [Hom.image_le]; intro _ z _; simp
  have i := Slot.Carve.trim s x y
  have b := Sub.dim_mono (h.preserves i)
  rwa [h.dim_image i,h.dim i,(c.trim l).1,(c.trim l).2,c.trim_mu l] at b

theorem plus (x y z) :
    G.res (s.muOn x y) + G.res (s.muOn y z) = G.res (s.muOn x z) := by
  have := h.mod
  rw [← Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := Slot.muOn s x y
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := HB.a (Slot.I s)
                           let q7 := Tropic.Step.zero q5
                           have q8 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl true true
                           have q9 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl false false
                           have q12 := fun (q3 : Tropic.Good q5 false false q6) => have q10 := (Tropic.Step.of_zero q5 ((Slot.a s)⁻¹) true (Iff.mpr q9 q3) :);
                             (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (HB.a_pos (Slot.I s)) (Iff.mp q8 q10) :)
                           let q13 := Tropic.Step.one q5
                           have q14 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q13 (@And.left _ _ this) q12
                           let q15 := HB.ell (Slot.I s)
                           let q16 := Slot.t s * Slot.ell s
                           let q17 := |q2|
                           let q18 := Tropic.Op.sub q5 q17 q16
                           let q19 := Tropic.Op.neg q5 q2
                           let q20 := Tropic.Op.sub q5 q17 q19
                           let q21 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h => Slot.t s)) (Tropic.fork q5 3 (fun h => q15)
                                                              (Tropic.fork q5 4 (fun h => q16) fun h => q18))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q19) (Tropic.fork q5 7 (fun h => q7) fun h => q20)) (Tropic.fork q5 9 (fun h =>
                             q17) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q17 q2) fun h => Tropic.Op.sub q5 q13 q15))) }
                           have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl)
                           have q23 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q22)
                           have q26 := fun (q24 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q7 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5
                             (Slot.t s) true q24)
                           have q27 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) (And.right (@And.right _ _ this)) q26 (Tropic.Mag.rootMark q5 (Scale.v G))
                           have q30 := fun (q28 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q7 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q15 true q28)
                           have q31 := Tropic.Step.prod_nz q5 (Slot.t s) q15 q16 rfl q26 q30
                           have q32 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q21 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) rfl q31
                           have q33 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q32
                           have q34 := Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q27 _ q33)
                           let q36 := Tropic.Step.two q5
                           have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q19 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl) (Tropic.Op.subRow q5 q17 q19)
                           have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q18 _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q17 _
                             (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl) (@Tropic.Op.subRow q5 q17 q16)))
                           have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q19 _ (@Tropic.spot_intro q5 q21 6 q19 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q7 _
                             (@Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) (@Tropic.Op.negRow q5 q2))) _ q38
                           have q40 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) rfl
                           have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q40
                           have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 6 q19 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) (Tropic.Op.negRow q5 q2)
                           have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 10 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q17 _
                             (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl) (@Tropic.Op.subRow q5 q17 q2)))
                           have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ q37) _ (@Tropic.Lin.rzTimes q5 q21 _ (@Tropic.Lin.radd q5 q21 q18 _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q16 _
                             (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl) (@Tropic.Op.subRow q5 q17 q16)) 2)
                           have q48 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47)
                           have q49 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                           have q50 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) q49
                           have q51 := Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.spot (Nat.pow 23 7)) q50
                           have q54 := @Iff.mp (q17 ≤ Slot.mu s) (Tropic.Good q5 true true q18) (Tropic.Op.leSub q5 q17 q16) (Slot.abs_muOn s x y)
                           have q55 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q54
                           have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q55 2
                           have q57 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q5 q21 10 _ 23 rfl rfl) (Tropic.Op.maxX q5 q2 q19)
                           have q68 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 11 _ 23 rfl rfl) q15 _ (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) q13 _
                             (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) (@Tropic.Op.subRow q5 q13 q15)))
                           have q72 := fun (q70 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q13 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q5 q15 q13) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q13 q15)
                             (@Tropic.Step.sign_cover q5 _ q70))
                           have q73 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q21 11 _ 23 rfl rfl) (Classical.byContradiction q72)
                           have q76 := fun (q67 : ¬Tropic.Cmp q5 q36 q15 q13) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) q67 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 0))) q69 (Tropic.Pack.spot (Nat.pow 23 11)) q73 :);
                             (Tropic.Lin.finish q5 q21 true q15 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot
                                (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q74) 0 (@Tropic.checked q5 q21 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q7 q15) (HB.ell_pos (Slot.I s))) :)
                           have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) (Classical.byContradiction q76) q30 (Tropic.Mag.twoMark q5 (Scale.v G))
                           have q94 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) (Tropic.Op.maxY q5 q2 q19)
                           have q98 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q5 q21 10 _ 23 rfl rfl) (Tropic.Op.maxX q5 q2 q19)
                           have q100 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) q49
                           have q101 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q18 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47)) (Tropic.Pack.spot (Nat.pow 23 7)) q100
                           have q110 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) 23 rfl rfl
                           have q112 := fun (q1 : ¬Scale.Mod G q2) => have q80 := (fun (q42 : Tropic.Cmp q5 q36 q2 q20) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) _ _
                             (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) q42 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q62 := (fun (q59 : Tropic.Good q5 true true q20) =>
                             have q60 := (Tropic.Step.sign_zero _ q20 (Tropic.Op.maxY q5 q2 q19) q59 :); (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) q60 :) :); have q64 := (fun
                             (q44 : ¬Tropic.Cmp q5 q36 q20 q16) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q44 :); have q53 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 4))) q52 2 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q57 _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) :); (Tropic.Lin.finish q5 q21 true q20 true
                             (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
                             (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
                             (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q58) 0 (@Tropic.checked q5 q21 _ 23 rfl rfl) q62 :) :);
                             have q65 := (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) _ _
                             (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) (Classical.byContradiction q64) q65 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q78 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q66 _ q77) :);
                             have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q34 _ q78)
                             (@Tropic.checked q5 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) q80 :); have q85 := (fun
                             (q82 : Tropic.Cmp q5 q36 q2 q16) => have q83 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 _ _ q23 _ q27) _ (@Tropic.Mag.plus q5 q21 _ _ q33 _ (@Tropic.Mag.plus q5 q21 _ _
                             (@Tropic.Mag.weak q5 q21 _ q36 q2 _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q82 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) (Tropic.Mag.twoMark q5
                             (Scale.v G))) _ q77)) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q1 q14 _ q83
                             (@Tropic.checked q5 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q85 :); have q91 := (fun
                             (q35 : ¬Tropic.Cmp q5 q36 q2 q18) => have q87 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q35 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                             (Nat.pow 23 4)) q86 (Tropic.Pack.spot (Nat.pow 23 5)) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q81 _ q88 :); (Tropic.Lin.finish q5 q21 false q2 true
                             (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
                             (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q89) 0 (@Tropic.checked q5 q21 _ 23 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) :) :);
                             have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1)
                             (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q104 := (fun (q102 : Tropic.Good q5 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1)
                             (Tropic.Step.sign_zero _ _ q102 q54) :); have q106 := (fun (q93 : ¬Tropic.Cmp q5 q36 q18 q16) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q93 :);
                             have q96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q95 2 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q94 _ q96 :);
                             have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q98 _ q97 :); (Tropic.Lin.finish q5 q21 true q18 false (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) 2)))
                             (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q99) 1 (@Tropic.checked q5 q21 _ 23 rfl rfl) q104 :) :); have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q5
                             (Scale.v G) q2 q13 q1) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) (Classical.byContradiction q106) q107
                             (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q77 _ q108) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q34 _ q109) q110 :); (Tropic.Mag.finish _ _ q111 :)
                           exact Classical.byContradiction q112)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := Slot.muOn s y z
                                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                       let q6 := HB.a (Slot.I s)
                                                                       let q7 := Tropic.Step.zero q5
                                                                       have q8 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl true true
                                                                       have q9 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl false false
                                                                       have q12 := fun (q3 : Tropic.Good q5 false false q6) => have q10 := (Tropic.Step.of_zero q5 ((Slot.a s)⁻¹) true (Iff.mpr q9 q3) :);
                                                                         (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (HB.a_pos (Slot.I s)) (Iff.mp q8 q10) :)
                                                                       let q13 := Tropic.Step.one q5
                                                                       have q14 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q13 (@And.left _ _ this) q12
                                                                       let q15 := HB.ell (Slot.I s)
                                                                       let q16 := Slot.t s * Slot.ell s
                                                                       let q17 := |q2|
                                                                       let q18 := Tropic.Op.sub q5 q17 q16
                                                                       let q19 := Tropic.Op.neg q5 q2
                                                                       let q20 := Tropic.Op.sub q5 q17 q19
                                                                       let q21 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                                                          Slot.t s)) (Tropic.fork q5 3 (fun h => q15) (Tropic.fork q5 4 (fun h => q16) fun h => q18))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                         (fun h => q19) (Tropic.fork q5 7 (fun h => q7) fun h => q20)) (Tropic.fork q5 9 (fun h => q17) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q17 q2) fun h =>
                                                                         Tropic.Op.sub q5 q13 q15))) }
                                                                       have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl)
                                                                       have q23 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                       have q26 := fun (q24 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q7 (Slot.t s))
                                                                         (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q24)
                                                                       have q27 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) (And.right
                                                                         (@And.right _ _ this)) q26 (Tropic.Mag.rootMark q5 (Scale.v G))
                                                                       have q30 := fun (q28 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q7 q15) (HB.ell_pos (Slot.I s))
                                                                         (Tropic.Step.of_zero q5 q15 true q28)
                                                                       have q31 := Tropic.Step.prod_nz q5 (Slot.t s) q15 q16 rfl q26 q30
                                                                       have q32 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q21 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) rfl q31
                                                                       have q33 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q32
                                                                       have q34 := Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q27 _ q33)
                                                                       let q36 := Tropic.Step.two q5
                                                                       have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q19 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl) (Tropic.Op.subRow q5 q17 q19)
                                                                       have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q18 _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q16 _
                                                                         (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl) (@Tropic.Op.subRow q5 q17 q16)))
                                                                       have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q19 _ (@Tropic.spot_intro q5 q21 6 q19 23 rfl rfl) q2 _
                                                                         (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q7 _ (@Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) (@Tropic.Op.negRow q5 q2))) _ q38
                                                                       have q40 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) rfl
                                                                       have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q40
                                                                       have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 6 q19 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) (Tropic.Op.negRow q5 q2)
                                                                       have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 10 _ 23 rfl rfl) q2 _
                                                                         (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl) (@Tropic.Op.subRow q5 q17 q2)))
                                                                       have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ q37) _ (@Tropic.Lin.rzTimes q5 q21 _ (@Tropic.Lin.radd q5 q21 q18 _
                                                                         (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 9 q17 23 rfl rfl)
                                                                         (@Tropic.Op.subRow q5 q17 q16)) 2)
                                                                       have q48 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47)
                                                                       have q49 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                                                       have q50 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) q49
                                                                       have q51 := Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.spot (Nat.pow 23 7)) q50
                                                                       have q54 := @Iff.mp (q17 ≤ Slot.mu s) (Tropic.Good q5 true true q18) (Tropic.Op.leSub q5 q17 q16) (Slot.abs_muOn s y z)
                                                                       have q55 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q54
                                                                       have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q55 2
                                                                       have q57 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q5 q21 10 _ 23 rfl rfl) (Tropic.Op.maxX q5 q2 q19)
                                                                       have q68 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 11 _ 23 rfl rfl) q15 _
                                                                         (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) (@Tropic.Op.subRow q5 q13 q15)))
                                                                       have q72 := fun (q70 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q13 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q5 q15 q13) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                         (@Tropic.Op.leSub q5 q13 q15) (@Tropic.Step.sign_cover q5 _ q70))
                                                                       have q73 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q21 11 _ 23 rfl rfl) (Classical.byContradiction q72)
                                                                       have q76 := fun (q67 : ¬Tropic.Cmp q5 q36 q15 q13) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) q67 :);
                                                                         have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q69 (Tropic.Pack.spot (Nat.pow 23 11)) q73 :);
                                                                         (Tropic.Lin.finish q5 q21 true q15 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q74) 0
                                                                            (@Tropic.checked q5 q21 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q7 q15) (HB.ell_pos (Slot.I s))) :)
                                                                       have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) (Classical.byContradiction q76) q30
                                                                         (Tropic.Mag.twoMark q5 (Scale.v G))
                                                                       have q94 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) (Tropic.Op.maxY q5 q2 q19)
                                                                       have q98 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q5 q21 10 _ 23 rfl rfl) (Tropic.Op.maxX q5 q2 q19)
                                                                       have q100 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q21 7 q7 23 rfl rfl) q49
                                                                       have q101 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q18 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47)) (Tropic.Pack.spot (Nat.pow 23 7)) q100
                                                                       have q110 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) 23 rfl rfl
                                                                       have q112 := fun (q1 : ¬Scale.Mod G q2) => have q80 := (fun (q42 : Tropic.Cmp q5 q36 q2 q20) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) q42 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) (Tropic.Mag.twoMark q5
                                                                         (Scale.v G)) :); have q62 := (fun (q59 : Tropic.Good q5 true true q20) => have q60 := (Tropic.Step.sign_zero _ q20 (Tropic.Op.maxY q5 q2 q19) q59 :);
                                                                         (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) q60 :) :); have q64 := (fun (q44 : ¬Tropic.Cmp q5 q36 q20 q16) =>
                                                                         have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q44 :); have q53 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 4))) q52 2 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q57 _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) :);
                                                                         (Tropic.Lin.finish q5 q21 true q20 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                                                                         (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 5))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q58) 0 (@Tropic.checked q5 q21 _ 23 rfl rfl) q62 :) :);
                                                                         have q65 := (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) (Classical.byContradiction q64) q65 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                         have q78 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q66 _ q77) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q34 _ q78)
                                                                         (@Tropic.checked q5 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                         (Tropic.spot_intro q5 q21 8 q20 23 rfl rfl) q80 :); have q85 := (fun (q82 : Tropic.Cmp q5 q36 q2 q16) => have q83 := (Tropic.Mag.plus _ _ _ _
                                                                         (@Tropic.Mag.plus q5 q21 _ _ q23 _ q27) _ (@Tropic.Mag.plus q5 q21 _ _ q33 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q36 q2 _
                                                                         (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q16 _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q82 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) (Tropic.Mag.twoMark q5
                                                                         (Scale.v G))) _ q77)) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q1 q14 _ q83 (@Tropic.checked q5 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :);
                                                                         have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q85 :); have q91 := (fun (q35 : ¬Tropic.Cmp q5 q36 q2 q18) =>
                                                                         have q87 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) q35 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                         (Nat.pow 23 4)) q86 (Tropic.Pack.spot (Nat.pow 23 5)) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q81 _ q88 :);
                                                                         (Tropic.Lin.finish q5 q21 false q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
                                                                         (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q89) 0
                                                                         (@Tropic.checked q5 q21 _ 23 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) :) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1)
                                                                         (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q104 := (fun (q102 : Tropic.Good q5 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91)
                                                                         (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) (Tropic.Step.sign_zero _ _ q102 q54) :); have q106 := (fun (q93 : ¬Tropic.Cmp q5 q36 q18 q16) =>
                                                                         have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) q93 :); have q96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 4))) q95 2 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q94 _ q96 :); have q99 := (Tropic.Lin.plus _ _ _ _
                                                                         (Tropic.Pack.spot (Nat.pow 23 10)) q98 _ q97 :); (Tropic.Lin.finish q5 q21 true q18 false (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl)
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                                         (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                                                         (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot
                                                                         (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.times (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q99) 1 (@Tropic.checked q5 q21 _ 23 rfl rfl) q104 :) :);
                                                                         have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q13 q1) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q21 5 q18 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 4 q16 23 rfl rfl) (Classical.byContradiction q106) q107 (Tropic.Mag.twoMark q5
                                                                         (Scale.v G)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q77 _ q108) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q5 q21 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 23 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q34 _ q109) q110 :);
                                                                         (Tropic.Mag.finish _ _ q111 :)
                                                                       exact Classical.byContradiction q112)),s.muOn_add]

theorem tight {x y} (c : s.Cell x y) :
    (((p s).slice x y).image (u s)).dim = m * G.res (s.muOn x y) := by
  let a := (p s).slice s.a x
  let b := (p s).slice x y
  let d := (p s).slice y s.b
  have e : a+b+d = Hom.id _ := by
    unfold a b d RadialView.slice
    rw [h.base.left,h.base.right]
    abel
  have i := dim_image_add_le (a+b) d (u s)
  rw [e,image_identity, h.dim (.refl _), ← s.muOn_full,
    ← h.plus s.a y s.b, ← h.plus s.a x y] at i
  linarith [dim_image_add_le a b (u s), h.bound c,
    h.bound ⟨le_rfl,c.1,c.2.1.trans c.2.2⟩, h.bound ⟨c.1.trans c.2.1,c.2.2,le_rfl⟩]

theorem stable (x) : (p s x).image (u s) ≤ u s := by
  rcases le_total x s.a with i|i
  · rw [h.base.of_le i,Hom.image_le]; intro _ z _; simp
  rcases le_total s.b x with j|j
  · rw [h.base.of_ge j,image_identity]
  have w := h.tight ⟨le_rfl,i,j⟩
  rw [h.base.slice_left] at w
  rw [← Sub.leak_eq_zero,(h.base.proj x).leak, ← h.base.right,← RadialView.slice,
    w,h.tight ⟨i,j,le_rfl⟩,h.dim (.refl _)]
  have k := h.plus s.a x s.b
  rw [s.muOn_full] at k
  rw [← k]
  ring

theorem image {t : Slot} (ht : t.Carve s) :
    (r t).image (u s) = u t := by
  apply Sub.eq_of_le_of_dim_ge (h.preserves ht)
  rw [h.dim_image ht,h.tight ht.cell,h.dim ht,ht.muOn]

theorem split_inj {l t} (d : s.SplitCell l t) :
    ((r l).pair (r t)).Injective := by
  rw [Hom.injective_iff]
  intro x e
  have u : r l x = 0 := by simpa using congrArg El.fst e
  have v : r t x = 0 := by simpa using congrArg El.snd e
  rw [← Hom.mem_ker,h.ker d.left,d.1,d.2.1,h.base.slice_left, Hom.mem_ker] at u
  rw [← Hom.mem_ker,h.ker d.right,d.2.2.1,RadialView.slice,h.base.right] at v
  simpa [u] using v

theorem split {l t} (d : s.SplitCell l t) :
    ((r l).pair (r t)).image (u s) = (u l).prod (u t) := by
  apply Sub.eq_of_le_of_dim_ge
  · rw [Hom.image_le]; intro _ x i
    rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
    simpa using And.intro
      (h.preserves d.left ((r l).mem_image_of_mem i))
      (h.preserves d.right ((r t).mem_image_of_mem i))
  · rw [(h.split_inj d).dim_image,Sub.dim_prod,h.dim d.left,h.dim d.right,h.dim (.refl _),
      ← d.mu,Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := HB.a (Slot.I l)
                                let q6 := Tropic.Step.zero q4
                                have q7 := Tropic.Step.inv_good q4 q5 ((Slot.a l)⁻¹) rfl true true
                                have q8 := Tropic.Step.inv_good q4 q5 ((Slot.a l)⁻¹) rfl false false
                                have q11 := fun (q2 : Tropic.Good q4 false false q5) => have q9 := (Tropic.Step.of_zero q4 ((Slot.a l)⁻¹) true (Iff.mpr q8 q2) :);
                                  (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (HB.a_pos (Slot.I l)) (Iff.mp q7 q9) :)
                                let q12 := Tropic.Step.one q4
                                have q13 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q12 (@And.left _ _ (@Slot.Carve.mod l s (@Slot.SplitCell.left s l t d) G (@mod G κ C s X r p u m h))) q11
                                let q14 := HB.ell (Slot.I l)
                                let q15 := Tropic.Op.sub q4 q12 q14
                                let q16 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => Slot.t l * Slot.ell l) (Tropic.fork q4 2 (fun h => Slot.t l) (Tropic.fork q4 3 (fun h => q14)
                                  fun h => q15)) }
                                have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl)
                                have q18 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q17)
                                have q19 := Tropic.spot_intro q4 q16 1 (Slot.t l * Slot.ell l) 11 rfl rfl
                                have q22 := fun (q20 : Tropic.Good q4 false false (Slot.t l)) => @Iff.mp (0 < Slot.t l) (¬Tropic.Good q4 true true (Slot.t l)) (Tropic.Op.ltNot q4 q6 (Slot.t l)) (Slot.t_pos l) (Tropic.Step.of_zero q4
                                  (Slot.t l) true q20)
                                have q25 := fun (q23 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q6 q14) (HB.ell_pos (Slot.I l)) (Tropic.Step.of_zero q4 q14 true q23)
                                have q26 := Tropic.Step.prod_nz q4 (Slot.t l) q14 (Slot.t l * Slot.ell l) rfl q22 q25
                                have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t l * Slot.ell l)
                                have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q16 2 (Slot.t l) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) _ _ q19 q27 q26
                                have q29 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q28
                                have q30 := And.right (@And.right _ _ (@Slot.Carve.mod l s (@Slot.SplitCell.left s l t d) G (@mod G κ C s X r p u m h)))
                                have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 (Slot.t l) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) q30 q22 (Tropic.Mag.rootMark q4 (Scale.v G))
                                have q33 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 4 q15 11 rfl rfl) q14 _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q12 _
                                  (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) (@Tropic.Op.subRow q4 q12 q14)))
                                have q37 := fun (q35 : ¬Tropic.Good q4 true false q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q4 q14 q12) (Slot.ell_lt l) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q12 q14) (@Tropic.Step.sign_cover q4 q15 q35))
                                have q38 := Tropic.Lin.ofGood q4 q16 true q14 false q15 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q16 4 q15 11 rfl rfl) (Classical.byContradiction q37)
                                have q41 := fun (q32 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q14 q12) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) q32 :);
                                  have q39 := (Tropic.Lin.plus q4 q16 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q34 (Tropic.Pack.spot (Nat.pow 11 4)) q38 :);
                                  (Tropic.Lin.finish q4 q16 true q14 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                     (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q39) 0 (@Tropic.checked q4 q16 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q6 q14) (HB.ell_pos (Slot.I l))) :)
                                have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) (Classical.byContradiction q41) q25 (Tropic.Mag.twoMark q4 (Scale.v G))
                                have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q29) _ (Tropic.Mag.plus _ _ _ _ q31 _ q42)
                                have q44 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                have q46 := fun (q1 : ¬Scale.Mod G (Slot.mu l)) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) _ _ q19 q1 q13 _ q43 q44 :); (Tropic.Mag.finish _ _ q45 :)
                                exact Classical.byContradiction q46)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                           let q5 := HB.a (Slot.I t)
                                                                           let q6 := Tropic.Step.zero q4
                                                                           have q7 := Tropic.Step.inv_good q4 q5 ((Slot.a t)⁻¹) rfl true true
                                                                           have q8 := Tropic.Step.inv_good q4 q5 ((Slot.a t)⁻¹) rfl false false
                                                                           have q11 := fun (q2 : Tropic.Good q4 false false q5) => have q9 := (Tropic.Step.of_zero q4 ((Slot.a t)⁻¹) true (Iff.mpr q8 q2) :);
                                                                             (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (HB.a_pos (Slot.I t)) (Iff.mp q7 q9) :)
                                                                           let q12 := Tropic.Step.one q4
                                                                           have q13 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q12 (@And.left _ _ (@Slot.Carve.mod t s (@Slot.SplitCell.right s l t d) G (@mod G κ C s X r p u m h))) q11
                                                                           let q14 := HB.ell (Slot.I t)
                                                                           let q15 := Tropic.Op.sub q4 q12 q14
                                                                           let q16 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => Slot.t t * Slot.ell t) (Tropic.fork q4 2 (fun h =>
                                                                             Slot.t t) (Tropic.fork q4 3 (fun h => q14) fun h => q15)) }
                                                                           have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl)
                                                                           have q18 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q17)
                                                                           have q19 := Tropic.spot_intro q4 q16 1 (Slot.t t * Slot.ell t) 11 rfl rfl
                                                                           have q22 := fun (q20 : Tropic.Good q4 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q4 true true (Slot.t t)) (Tropic.Op.ltNot q4 q6 (Slot.t t))
                                                                             (Slot.t_pos t) (Tropic.Step.of_zero q4 (Slot.t t) true q20)
                                                                           have q25 := fun (q23 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q6 q14) (HB.ell_pos (Slot.I t))
                                                                             (Tropic.Step.of_zero q4 q14 true q23)
                                                                           have q26 := Tropic.Step.prod_nz q4 (Slot.t t) q14 (Slot.t t * Slot.ell t) rfl q22 q25
                                                                           have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t t * Slot.ell t)
                                                                           have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q16 2 (Slot.t t) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) _ _ q19 q27 q26
                                                                           have q29 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q28
                                                                           have q30 := And.right (@And.right _ _ (@Slot.Carve.mod t s (@Slot.SplitCell.right s l t d) G (@mod G κ C s X r p u m h)))
                                                                           have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 (Slot.t t) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) q30 q22
                                                                             (Tropic.Mag.rootMark q4 (Scale.v G))
                                                                           have q33 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 4 q15 11 rfl rfl) q14 _
                                                                             (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q12 _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) (@Tropic.Op.subRow q4 q12 q14)))
                                                                           have q37 := fun (q35 : ¬Tropic.Good q4 true false q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q4 q14 q12) (Slot.ell_lt t) (@Iff.mpr _ _
                                                                             (@Tropic.Op.leSub q4 q12 q14) (@Tropic.Step.sign_cover q4 q15 q35))
                                                                           have q38 := Tropic.Lin.ofGood q4 q16 true q14 false q15 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q16 4 q15 11 rfl rfl) (Classical.byContradiction q37)
                                                                           have q41 := fun (q32 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q14 q12) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                             (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) q32 :); have q39 := (Tropic.Lin.plus q4 q16 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q34
                                                                             (Tropic.Pack.spot (Nat.pow 11 4)) q38 :); (Tropic.Lin.finish q4 q16 true q14 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl)
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                                                                                                          (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4))))
                                                                                                                          (Tropic.Lin.plus _ _ _ _ _ q33 _ q39) 0 (@Tropic.checked q4 q16 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q6 q14)
                                                                             (HB.ell_pos (Slot.I t))) :)
                                                                           have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl)
                                                                             (Classical.byContradiction q41) q25 (Tropic.Mag.twoMark q4 (Scale.v G))
                                                                           have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q29) _ (Tropic.Mag.plus _ _ _ _ q31 _ q42)
                                                                           have q44 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                             (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 11 3))))))) 11 rfl rfl
                                                                           have q46 := fun (q1 : ¬Scale.Mod G (Slot.mu t)) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                             (Tropic.spot_intro q4 q16 0 q12 11 rfl rfl) _ _ q19 q1 q13 _ q43 q44 :); (Tropic.Mag.finish _ _ q45 :)
                                                                           exact Classical.byContradiction q46)),mul_add]

end Reed

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s} (hs : z.Live s)
include u hs

set_option maxHeartbeats 4000000 in
theorem res {t} (ht : t ≤ s) :
    (z.res s t).image (z.restrict U s.mu) = z.restrict U t.mu := by
  rw [← u.ev_eq hs z.wide_floor.width (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := z.toParams
                                           let q3 := q2.toSettings
                                           let q4 := Scale.v q3.sharp
                                           let q5 := Params.floorWide q2
                                           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                           let q9 := Tropic.Step.two q8
                                           let q10 := Tropic.Step.one q8
                                           let q11 := Tropic.Op.sub q8 q5 q10
                                           let q12 := Slot.mu s - q5
                                           let q13 := max q12 0
                                           let q14 := Slot.t s * Slot.ell s
                                           let q15 := Tropic.Step.zero q8
                                           let q16 := Tropic.Op.sub q8 q13 q15
                                           let q17 := HB.ell (Slot.I s)
                                           let q18 := Tropic.Op.sub q8 q10 q17
                                           let q19 := Params.slotCap q2
                                           let q20 := Tropic.Op.sub q8 (Slot.t s) q19
                                           let q21 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                           have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q23 := Tropic.Op.sub q8 (Scale.v ⊥) q21
                                           let q24 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q16) fun h => q15) (Tropic.fork q8 2 (fun h => q13)
                                                                              (Tropic.fork q8 3 (fun h => q12) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q14) fun h => Tropic.Op.sub q8 q13 q12) (Tropic.fork q8 7 (fun h =>
                                                                              q18) (Tropic.fork q8 8 (fun h => q17) fun h => q10)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q11) fun h => q20) (Tropic.fork q8 12
                                             (fun h => q19) (Tropic.fork q8 13 (fun h => Slot.t s) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h => q21) fun h => 2) (Tropic.fork q8 17 (fun h =>
                                             Tropic.Op.sub q8 (Scale.v ⊥) 2) (Tropic.fork q8 18 (fun h => Scale.v ⊥) fun h => q23)))) }
                                           have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl)
                                             (Tropic.Op.subRow q8 q14 q5)
                                           have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q24 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl)
                                             (Tropic.Op.subRow q8 q13 q12)
                                           have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                           have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (@Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _ (@Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _
                                             (@Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17))) _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q11 _ (@Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) q10 _
                                             (@Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) q5 _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) (@Tropic.Op.subRow q8 q5 q10)))
                                           have q29 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                           have q32 := fun (q30 : ¬Tropic.Good q8 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q15 q17) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q30)
                                           have q33 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) (Classical.byContradiction q32)
                                           have q35 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q5 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                           let q36 := Scale.v q3.u
                                           let q37 := q3.bar
                                           have q38 := @Iff.mp _ (¬Tropic.Cmp q8 q36 q37 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                           have q39 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q37 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                           have q40 := Tropic.spot_intro q8 q24 13 (Slot.t s) 23 rfl rfl
                                           have q43 := fun (q41 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q15 (Slot.t s)) (Slot.t_pos s)
                                             (Tropic.Step.of_zero q8 (Slot.t s) true q41)
                                           have q46 := fun (q44 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q15 q17) (HB.ell_pos (Slot.I s))
                                             (Tropic.Step.of_zero q8 q17 true q44)
                                           have q47 := Tropic.Step.prod_nz q8 (Slot.t s) q17 q14 rfl q43 q46
                                           have q48 := Tropic.Mag.ofMul _ _ _ _ q40 _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl) rfl q47
                                           have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 14 _ 23 rfl rfl) (Tropic.Mag.rootMark q8 q19)
                                           have q50 := Tropic.Mag.ofUnit _ _ q19 _ q48
                                           have q51 := @Iff.mp _ (¬Tropic.Cmp q8 q36 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                           have q52 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 14 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q51)
                                             (Tropic.Mag.twoMark q8 q19)
                                           have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q24 16 2 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
                                           have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (@Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _
                                             (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17))) 2
                                           have q56 := Tropic.spot_intro q8 q24 18 (Scale.v ⊥) 23 rfl rfl
                                           have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 19 q23 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) _ _ q56 (Tropic.Op.subRow q8 (Scale.v ⊥) q21)
                                           have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 17 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 16 2 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q8 q24 18 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q57
                                           have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55) _ q58
                                           have q62 := fun (q60 : ¬Tropic.Good q8 true false q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q8 q17 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q10 q17)
                                             (@Tropic.Step.sign_cover q8 q18 q60))
                                           have q63 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) (Classical.byContradiction q62)
                                           have q64 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q63 2
                                           have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q59) _ q64
                                           have q66 := Tropic.spot_intro q8 q24 17 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 23 rfl rfl
                                           have q67 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                                           have q69 := @Iff.mp _ (Tropic.Good q8 false false q23) (Tropic.Op.eqSub q8 (Scale.v ⊥) q21) rfl
                                           have q70 := Tropic.Lin.ofGood q8 q24 true q17 true q23 (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.spot_intro q8 q24 19 q23 23 rfl rfl) (Tropic.Step.of_zero _ _ true q69)
                                           have q74 := fun (q53 : ¬Tropic.Promo q8 true q17 q21) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) q53 :); have q71 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 17))
                                             (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q66 q67) _ q71 :); (Tropic.Lin.finish q8 q24 true q17 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1)
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 23 9))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17))
                                                                                                      (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))))
                                                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))))
                                                                                                      (Tropic.Lin.plus _ _ _ _ _ q65 _ q72) 1 (@Tropic.checked q8 q24 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q15 q17) (HB.ell_pos
                                             (Slot.I s))) :)
                                           have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
                                           have q76 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                             (Tropic.Step.cmp_link _ q9 _ _ q75 q46) (Tropic.Mag.twoMark q8 q19)
                                           have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q49) _ (Tropic.Mag.plus _ _ _ _ q52 _ q76)
                                           have q78 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) q75 q46 (Tropic.Mag.twoMark q8 q19)
                                           have q80 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _
                                             (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17)) _ (@Tropic.Lin.radd q8 q24 q11 _
                                             (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) q5 _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) (@Tropic.Op.subRow q8 q5 q10)))
                                           have q84 := fun (q81 : Tropic.Cmp q8 q9 q5 q17) => have q82 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q8 q24 q19 _ q78 _ (@Tropic.Mag.weak q8 q24 q19 q9 q5 _
                                             (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q81 (@Tropic.Step.cmp_z q8 q19 q5 q10 q35) (Tropic.Mag.twoMark q8 q19))) :);
                                             have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q35 q39 _ q82 (@Tropic.checked q8 q24 _ 23 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q83 :)
                                           have q85 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q84
                                           have q86 := Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q85
                                           have q89 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _
                                             (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17)))
                                           have q91 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) (Classical.byContradiction q32)
                                           have q95 := fun (q93 : Tropic.Good q8 true true q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q8 q17 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q10 q17) q93)
                                           have q97 := fun (q88 : ¬Tropic.Cmp q8 q9 q18 q10) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) q88 :); have q92 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q90 (Tropic.Pack.spot (Nat.pow 23 8)) q91 :);
                                             (Tropic.Lin.finish q8 q24 true q18 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q95 :)
                                           have q101 := fun (q98 : Tropic.Good q8 false false q18) => have q99 := (@Iff.mpr _ (Tropic.Good q8 true true q18) (Tropic.Op.leSub q8 q10 q17) (Tropic.Step.of_zero _ _ true q98) :);
                                             (@Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q8 q17 q10) (Slot.ell_lt s) q99 :)
                                           have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (Classical.byContradiction q97) q101 (Tropic.Mag.twoMark q8 q19)
                                           have q105 := fun (q87 : Tropic.Cmp q8 q9 q5 q18) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q87
                                             (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q8 q19) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _
                                             (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) (@Tropic.checked q8 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
                                           have q106 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q105
                                           have q110 := fun (q79 : ¬Tropic.Cmp q8 q9 q5 q11) => have q107 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) q79 :); have q108 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q107 :);
                                             (Tropic.Lin.finish q8 q24 false q5 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q108) 0
                                                (@Tropic.checked q8 q24 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q35) :)
                                           have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) (Classical.byContradiction q110) (Tropic.Step.cmp_z _ _ _ _ q35)
                                             (Tropic.Mag.twoMark q8 q19)
                                           have q115 := fun (q112 : Tropic.Good q8 false false q11) => have q113 := (@Iff.mpr _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q5 q10) (Tropic.Step.of_zero _ _ true q112) :);
                                             (@Iff.mp (1 < q5) _ (Tropic.Op.ltNot q8 q10 q5) (And.left (Params.gaps_floorWide q2)) q113 :)
                                           have q119 := @Iff.mp _ (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ hs))
                                           have q120 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q8 q24 11 q20 23 rfl rfl) q119
                                           have q124 := fun (q117 : ¬Tropic.Promo q8 true (Slot.t s) q19) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) q117 :);
                                             have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q120 :);
                                             have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ _ _ (@Tropic.Lin.radd q8 q24 q20 _ (@Tropic.spot_intro q8 q24 11 q20 23 rfl rfl) q19 _
                                             (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) _ _ q40 (@Tropic.Op.subRow q8 _ q19))) _ q121 :);
                                             (Tropic.Lin.finish q8 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 13)) q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
                                                (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 11))))) q122 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q15 (Slot.t s)) (Slot.t_pos s)) :)
                                           have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                                           have q126 := Tropic.Mag.weak _ _ _ q9 _ _ q40 _ _ (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) q125 q43 (Tropic.Mag.twoMark q8 q19)
                                           have q129 := fun (q34 : Tropic.Cmp q8 q9 q11 q14) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl) q34 q115
                                             (Tropic.Mag.twoMark q8 q19) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q111) _ (Tropic.Mag.plus _ _ _ _ q116 _ q126) :);
                                             have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q77 _ q127)
                                             (@Tropic.checked q8 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :)
                                           have q130 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl) q129
                                           have q131 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q130
                                           have q134 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q16 _ (@Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) q15 _
                                             (@Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q13 _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl) (@Tropic.Op.subRow q8 q13 q15)))
                                           have q135 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                           have q136 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q135
                                           have q137 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) (Tropic.Op.maxY q8 q12 q15)
                                           have q138 := Tropic.Lin.plus q8 q24 true q13 (Tropic.Pack.spot (Nat.pow 23 1)) q136 (Tropic.Pack.spot (Nat.pow 23 0)) q137
                                           have q140 := fun (q133 : ¬Tropic.Good q8 true false q13) => Tropic.Lin.finish q8 q24 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q138) 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q133
                                           have q142 := fun (q132 : Tropic.Promo q8 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q132 (Classical.byContradiction q140)
                                           have q143 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl) q142
                                           have q144 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) (Classical.byContradiction q62)
                                           have q151 := fun (q149 : Tropic.Good q8 true true q11) => @Iff.mp (1 < q5) _ (Tropic.Op.ltNot q8 q10 q5) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q5 q10) q149)
                                           have q153 := fun (q6 : ¬Tropic.Cmp q8 q9 q11 (Tropic.Op.sub q8 q13 q12)) => have q145 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q24 6 _ 23 rfl rfl) q6 :);
                                             have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q145 (Tropic.Pack.spot (Nat.pow 23 7)) q144 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                             (Nat.pow 23 2)) q143 _ q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q131) _ q147 :);
                                             (Tropic.Lin.finish q8 q24 true q11 true (Tropic.Pack.spot (Nat.pow 23 10)) (@Tropic.spot_intro q8 _ 10 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 7))))) q148 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q151 :)
                                           have q154 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153) q115
                                           have q155 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q8 q12 q15 q154)
                                           have q156 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) q155
                                           have q157 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                           have q158 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q157
                                           have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q156
                                           have q160 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl)
                                             (Tropic.Op.subRow q8 q13 q15)
                                           have q161 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q160) _ q159
                                           have q169 := fun (q1 : ¬AlmostLE q4 (Slot.mu s) q5) => have q164 := (fun (q163 : ¬Tropic.Cmp q8 q4 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q163) :); have q167 := (fun
                                             (q162 : Tropic.Good q8 true true q13) => have q165 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q140) q162 :); (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q164) q39 q165 :) :); (Tropic.Lin.finish q8 q24 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 23 0))))) q161 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q167 :)
                                           exact Classical.byContradiction q169)), ← Hom.image_comp,
    z.res_ev hs ht z.wide_floor.width]
  have i := hs.mono ht
  exact u.ev_eq i z.wide_floor.width (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toParams
                                          let q3 := q2.toSettings
                                          let q4 := Scale.v q3.sharp
                                          let q5 := Params.floorWide q2
                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                          let q9 := Tropic.Step.two q8
                                          let q10 := Tropic.Step.one q8
                                          let q11 := Tropic.Op.sub q8 q5 q10
                                          let q12 := Slot.mu t - q5
                                          let q13 := max q12 0
                                          let q14 := Slot.t t * Slot.ell t
                                          let q15 := Tropic.Step.zero q8
                                          let q16 := Tropic.Op.sub q8 q13 q15
                                          let q17 := HB.ell (Slot.I t)
                                          let q18 := Tropic.Op.sub q8 q10 q17
                                          let q19 := Params.slotCap q2
                                          let q20 := Tropic.Op.sub q8 (Slot.t t) q19
                                          let q21 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                          have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q23 := Tropic.Op.sub q8 (Scale.v ⊥) q21
                                          let q24 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q16) fun h => q15) (Tropic.fork q8 2 (fun h => q13)
                                                                             (Tropic.fork q8 3 (fun h => q12) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q14) fun h => Tropic.Op.sub q8 q13 q12) (Tropic.fork q8 7 (fun h =>
                                                                             q18) (Tropic.fork q8 8 (fun h => q17) fun h => q10)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q11) fun h => q20) (Tropic.fork q8 12
                                            (fun h => q19) (Tropic.fork q8 13 (fun h => Slot.t t) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h => q21) fun h => 2) (Tropic.fork q8 17 (fun h =>
                                            Tropic.Op.sub q8 (Scale.v ⊥) 2) (Tropic.fork q8 18 (fun h => Scale.v ⊥) fun h => q23)))) }
                                          have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl)
                                            (Tropic.Op.subRow q8 q14 q5)
                                          have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q24 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl)
                                            (Tropic.Op.subRow q8 q13 q12)
                                          have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                          have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (@Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _ (@Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _
                                            (@Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17))) _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q11 _ (@Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) q10 _
                                            (@Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) q5 _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) (@Tropic.Op.subRow q8 q5 q10)))
                                          have q29 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                          have q32 := fun (q30 : ¬Tropic.Good q8 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q15 q17) (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q30)
                                          have q33 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) (Classical.byContradiction q32)
                                          have q35 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q5 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                          let q36 := Scale.v q3.u
                                          let q37 := q3.bar
                                          have q38 := @Iff.mp _ (¬Tropic.Cmp q8 q36 q37 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                          have q39 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q37 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                          have q40 := Tropic.spot_intro q8 q24 13 (Slot.t t) 23 rfl rfl
                                          have q43 := fun (q41 : Tropic.Good q8 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q15 (Slot.t t)) (Slot.t_pos t)
                                            (Tropic.Step.of_zero q8 (Slot.t t) true q41)
                                          have q46 := fun (q44 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q15 q17) (HB.ell_pos (Slot.I t)) (Tropic.Step.of_zero q8 q17 true q44)
                                          have q47 := Tropic.Step.prod_nz q8 (Slot.t t) q17 q14 rfl q43 q46
                                          have q48 := Tropic.Mag.ofMul _ _ _ _ q40 _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl) rfl q47
                                          have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 14 _ 23 rfl rfl) (Tropic.Mag.rootMark q8 q19)
                                          have q50 := Tropic.Mag.ofUnit _ _ q19 _ q48
                                          have q51 := @Iff.mp _ (¬Tropic.Cmp q8 q36 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                          have q52 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 14 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q51)
                                            (Tropic.Mag.twoMark q8 q19)
                                          have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q24 16 2 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
                                          have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (@Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _
                                            (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17))) 2
                                          have q56 := Tropic.spot_intro q8 q24 18 (Scale.v ⊥) 23 rfl rfl
                                          have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 19 q23 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) _ _ q56 (Tropic.Op.subRow q8 (Scale.v ⊥) q21)
                                          have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 17 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 16 2 23 rfl rfl) _ _
                                            (@Tropic.spot_intro q8 q24 18 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q57
                                          have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55) _ q58
                                          have q62 := fun (q60 : ¬Tropic.Good q8 true false q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q8 q17 q10) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q10 q17)
                                            (@Tropic.Step.sign_cover q8 q18 q60))
                                          have q63 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) (Classical.byContradiction q62)
                                          have q64 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q63 2
                                          have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q59) _ q64
                                          have q66 := Tropic.spot_intro q8 q24 17 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 23 rfl rfl
                                          have q67 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                                          have q69 := @Iff.mp _ (Tropic.Good q8 false false q23) (Tropic.Op.eqSub q8 (Scale.v ⊥) q21) rfl
                                          have q70 := Tropic.Lin.ofGood q8 q24 true q17 true q23 (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.spot_intro q8 q24 19 q23 23 rfl rfl) (Tropic.Step.of_zero _ _ true q69)
                                          have q74 := fun (q53 : ¬Tropic.Promo q8 true q17 q21) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) q53 :); have q71 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 17))
                                            (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q66 q67) _ q71 :); (Tropic.Lin.finish q8 q24 true q17 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1)
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 23 9))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17))
                                                                                                     (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))))
                                                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))))
                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q65 _ q72) 1 (@Tropic.checked q8 q24 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q15 q17) (HB.ell_pos
                                            (Slot.I t))) :)
                                          have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
                                          have q76 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                            (Tropic.Step.cmp_link _ q9 _ _ q75 q46) (Tropic.Mag.twoMark q8 q19)
                                          have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q49) _ (Tropic.Mag.plus _ _ _ _ q52 _ q76)
                                          have q78 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 15 q21 23 rfl rfl) q75 q46 (Tropic.Mag.twoMark q8 q19)
                                          have q80 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _
                                            (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17)) _ (@Tropic.Lin.radd q8 q24 q11 _
                                            (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) q5 _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) (@Tropic.Op.subRow q8 q5 q10)))
                                          have q84 := fun (q81 : Tropic.Cmp q8 q9 q5 q17) => have q82 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q8 q24 q19 _ q78 _ (@Tropic.Mag.weak q8 q24 q19 q9 q5 _
                                            (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q81 (@Tropic.Step.cmp_z q8 q19 q5 q10 q35) (Tropic.Mag.twoMark q8 q19))) :);
                                            have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q35 q39 _ q82 (@Tropic.checked q8 q24 _ 23 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q83 :)
                                          have q85 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q84
                                          have q86 := Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q85
                                          have q89 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q18 _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q17 _
                                            (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q17)))
                                          have q91 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q24 8 q17 23 rfl rfl) (Classical.byContradiction q32)
                                          have q95 := fun (q93 : Tropic.Good q8 true true q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q8 q17 q10) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q10 q17) q93)
                                          have q97 := fun (q88 : ¬Tropic.Cmp q8 q9 q18 q10) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) q88 :); have q92 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q90 (Tropic.Pack.spot (Nat.pow 23 8)) q91 :);
                                            (Tropic.Lin.finish q8 q24 true q18 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q95 :)
                                          have q101 := fun (q98 : Tropic.Good q8 false false q18) => have q99 := (@Iff.mpr _ (Tropic.Good q8 true true q18) (Tropic.Op.leSub q8 q10 q17) (Tropic.Step.of_zero _ _ true q98) :);
                                            (@Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q8 q17 q10) (Slot.ell_lt t) q99 :)
                                          have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) (Classical.byContradiction q97) q101 (Tropic.Mag.twoMark q8 q19)
                                          have q105 := fun (q87 : Tropic.Cmp q8 q9 q5 q18) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q87
                                            (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q8 q19) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _
                                            (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) (@Tropic.checked q8 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
                                          have q106 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) q105
                                          have q110 := fun (q79 : ¬Tropic.Cmp q8 q9 q5 q11) => have q107 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) q79 :); have q108 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q107 :);
                                            (Tropic.Lin.finish q8 q24 false q5 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q108) 0
                                               (@Tropic.checked q8 q24 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q35) :)
                                          have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) (Classical.byContradiction q110) (Tropic.Step.cmp_z _ _ _ _ q35)
                                            (Tropic.Mag.twoMark q8 q19)
                                          have q115 := fun (q112 : Tropic.Good q8 false false q11) => have q113 := (@Iff.mpr _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q5 q10) (Tropic.Step.of_zero _ _ true q112) :);
                                            (@Iff.mp (1 < q5) _ (Tropic.Op.ltNot q8 q10 q5) (And.left (Params.gaps_floorWide q2)) q113 :)
                                          have q119 := @Iff.mp _ (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 (Slot.t t) q19) (@And.right _ _ (@And.right _ _ i))
                                          have q120 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q8 q24 11 q20 23 rfl rfl) q119
                                          have q124 := fun (q117 : ¬Tropic.Promo q8 true (Slot.t t) q19) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) q117 :);
                                            have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q120 :);
                                            have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ _ _ (@Tropic.Lin.radd q8 q24 q20 _ (@Tropic.spot_intro q8 q24 11 q20 23 rfl rfl) q19 _
                                            (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) _ _ q40 (@Tropic.Op.subRow q8 _ q19))) _ q121 :);
                                            (Tropic.Lin.finish q8 q24 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 23 13)) q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
                                               (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 23 11))))) q122 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q15 (Slot.t t)) (Slot.t_pos t)) :)
                                          have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                                          have q126 := Tropic.Mag.weak _ _ _ q9 _ _ q40 _ _ (Tropic.spot_intro q8 q24 12 q19 23 rfl rfl) q125 q43 (Tropic.Mag.twoMark q8 q19)
                                          have q129 := fun (q34 : Tropic.Cmp q8 q9 q11 q14) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 10 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl) q34 q115
                                            (Tropic.Mag.twoMark q8 q19) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q111) _ (Tropic.Mag.plus _ _ _ _ q116 _ q126) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q8 q24 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q77 _ q127) (@Tropic.checked q8 q24 _ 23 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q128 :)
                                          have q130 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 5 q14 23 rfl rfl) q129
                                          have q131 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q130
                                          have q134 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q16 _ (@Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) q15 _
                                            (@Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q13 _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl) (@Tropic.Op.subRow q8 q13 q15)))
                                          have q135 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                          have q136 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q135
                                          have q137 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) (Tropic.Op.maxY q8 q12 q15)
                                          have q138 := Tropic.Lin.plus q8 q24 true q13 (Tropic.Pack.spot (Nat.pow 23 1)) q136 (Tropic.Pack.spot (Nat.pow 23 0)) q137
                                          have q140 := fun (q133 : ¬Tropic.Good q8 true false q13) => Tropic.Lin.finish q8 q24 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl) (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q138) 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q133
                                          have q142 := fun (q132 : Tropic.Promo q8 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q132 (Classical.byContradiction q140)
                                          have q143 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl) q142
                                          have q144 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q24 7 q18 23 rfl rfl) (Classical.byContradiction q62)
                                          have q151 := fun (q149 : Tropic.Good q8 true true q11) => @Iff.mp (1 < q5) _ (Tropic.Op.ltNot q8 q10 q5) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q5 q10) q149)
                                          have q153 := fun (q6 : ¬Tropic.Cmp q8 q9 q11 (Tropic.Op.sub q8 q13 q12)) => have q145 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q24 6 _ 23 rfl rfl) q6 :);
                                            have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q145 (Tropic.Pack.spot (Nat.pow 23 7)) q144 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                            (Nat.pow 23 2)) q143 _ q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q131) _ q147 :);
                                            (Tropic.Lin.finish q8 q24 true q11 true (Tropic.Pack.spot (Nat.pow 23 10)) (@Tropic.spot_intro q8 _ 10 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 7))))) q148 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q151 :)
                                          have q154 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153) q115
                                          have q155 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q8 q12 q15 q154)
                                          have q156 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) q155
                                          have q157 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                          have q158 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) q157
                                          have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q156
                                          have q160 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q24 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q8 q24 2 q13 23 rfl rfl)
                                            (Tropic.Op.subRow q8 q13 q15)
                                          have q161 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q160) _ q159
                                          have q169 := fun (q1 : ¬AlmostLE q4 (Slot.mu t) q5) => have q164 := (fun (q163 : ¬Tropic.Cmp q8 q4 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q163) :); have q167 := (fun
                                            (q162 : Tropic.Good q8 true true q13) => have q165 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q140) q162 :); (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q164) q39 q165 :) :); (Tropic.Lin.finish q8 q24 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 23 0))))) q161 0 (@Tropic.checked q8 q24 _ 23 rfl rfl) q167 :)
                                          exact Classical.byContradiction q169))

theorem cold :
    Reed s (z.res s) z.rad (fun t => z.restrict U t.mu) (z.mass U) where
  mod := by (set_option backward.isDefEq.respectTransparency false in
             let q2 := z.toParams
             let q3 := q2.toSettings
             let q4 := q3.G
             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
             let q8 := Scale.v q4
             let q9 := HB.a (Slot.I s)
             let q10 := Tropic.Step.one q7
             let q12 := (Slot.a s)⁻¹
             have q13 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
             let q14 := Scale.v (Params.d q2)
             let q15 := q3.bar
             have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q15 q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
             let q17 := Scale.v q3.r
             have q18 := Tropic.Step.cmp_link q7 q17 q15 q10 (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q16)
             let q19 := Params.slotCap q2
             let q20 := Params.floorWide q2
             let q21 := Scale.v q3.h
             let q22 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q19) q20) q14) q17) q21
             have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q22)
             have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
             have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
             let q26 := Tropic.Op.sub q7 q12 q19
             let q27 := Tropic.Op.sub q7 (Slot.t s) q19
             let q28 := Tropic.Op.sub q7 (HB.b (Slot.I s)) q19
             let q29 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 3
                                                (fun h => q19) fun h => q20))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q20) fun h => q14) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q14) (Tropic.fork q7 8
                                                (fun h => q15) fun h => q21)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 q8)
               (Tropic.fork q7 13 (fun h => q26) fun h => q12))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q27) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => q28) (Tropic.fork q7 18 (fun h => HB.b (Slot.I s)) fun h =>
               Tropic.Op.sub q7 (HB.b (Slot.I s)) q9)))) }
             have q30 := Tropic.spot_intro q7 q29 2 (Tropic.Step.cost q7 q19) 11 rfl rfl
             have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q10 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q30 q25)
             let q32 := Scale.v q3.u
             have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q32 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
             let q34 := Tropic.Step.two q7
             have q35 := Tropic.Mag.weak q7 q29 q22 q34 q19 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) (Tropic.Step.cost q7 q19) (Tropic.Pack.spot (Nat.pow 11 2)) q30 (Tropic.Step.cost_lb q7 q19)
               (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q7 q22)
             have q38 := @Iff.mp _ (Tropic.Good q7 true true q26) (Tropic.Op.leSub q7 q12 q19) (@And.left _ _ (@And.right _ _ hs))
             have q39 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q29 13 q26 11 rfl rfl) q38
             let q43 := Tropic.Step.zero q7
             have q45 := fun (q42 : Tropic.Good q7 true true q12) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q43 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q9 q12 rfl _ _) q42)
             have q47 := fun (q36 : ¬Tropic.Promo q7 true q12 q19) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 3))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ q12 _ (@Tropic.Lin.radd q7 q29 q26 _
               (@Tropic.spot_intro q7 q29 13 q26 11 rfl rfl) q19 _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) q12 _ (Tropic.spot_intro q7 q29 14 q12 11 rfl rfl) (@Tropic.Op.subRow q7 q12 q19))) _ q40 :);
               (Tropic.Lin.finish q7 q29 true q12 true (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.spot_intro q7 q29 14 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13))
                  (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))))) q41 0
                  (@Tropic.checked q7 q29 _ 11 rfl rfl) q45 :)
             have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
             have q51 := fun (q49 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q43 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q9 q12 rfl _ _)
               (@Tropic.Step.of_zero q7 q12 _ q49))
             have q52 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q29 14 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) q48 q51 (Tropic.Mag.twoMark q7 q22)
             have q53 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q35 _ q52)
             have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q20 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
             have q56 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl)
             have q57 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ q20 q24)
             have q58 := @Iff.mp _ (¬Tropic.Cmp q7 q32 q20 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
             have q59 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q29 4 q20 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 5 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q7 q22)
             have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q56) _ (Tropic.Mag.plus _ _ _ _ q57 _ q59)
             have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 4 q20 11 rfl rfl) q55 q18 _ q60 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q62 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q14 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
             have q63 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ q14 (Tropic.Mag.leftMark _ _ _ _ q23))
             have q64 := @Iff.mp _ (¬Tropic.Cmp q7 q32 q14 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
             have q65 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q29 6 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 7 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q7 q22)
             have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q56) _ (Tropic.Mag.plus _ _ _ _ q63 _ q65)
             have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q14 11 rfl rfl) q62 q18 _ q66 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q70 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ q21 (Tropic.Mag.rootMark q7 q22))
             have q71 := @Iff.mp _ (¬Tropic.Cmp q7 q17 q21 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q13))
             have q72 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q29 9 q21 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 10 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.twoMark q7 q22)
             have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q56) _ (Tropic.Mag.plus _ _ _ _ q70 _ q72)
             have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q21 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q13))) q18 _ q73
               (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q75 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
             have q76 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 12 _ 11 rfl rfl) q75
             have q77 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q8 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q13))
             have q78 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q29 11 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q7 q22)
             have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q56) _ (Tropic.Mag.plus _ _ _ _ q76 _ q78)
             have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 11 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q13))) q18 _ q79
               (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q82 := fun (q11 : ¬Tropic.Cmp q7 q8 q12 q10) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 14 q12 11 rfl rfl) q11 q18 _ q53
               (@Tropic.checked q7 q29 _ 11 rfl rfl) :); have q68 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q61) q67 :); have q69 := (Tropic.Mag.joinOut _ _ _ _ q68 (@Tropic.Mag.forceOut q7 q29 q22 q14 q10 _
               (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) q15 _ (@Tropic.spot_intro q7 q29 8 q15 11 rfl rfl) q16 q18 _ (@Tropic.Mag.weak q7 q29 q22 q17 q15 _ (@Tropic.spot_intro q7 q29 8 q15 11 rfl rfl) q10 _
               (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rightMark q7 q22 _ q17 q23)) (@Tropic.checked q7 q29 _ 11 rfl rfl)) :); have q81 := (Tropic.Mag.joinOut _ _ _ _
               (Tropic.Mag.joinOut _ _ _ _ q69 q74) q80 :); (Tropic.Mag.finish _ _ q81 :)
             have q84 := Tropic.spot_intro q7 q29 16 (Slot.t s) 11 rfl rfl
             have q87 := @Iff.mp _ (Tropic.Good q7 true true q27) (Tropic.Op.leSub q7 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ hs))
             have q88 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q29 15 q27 11 rfl rfl) q87
             have q92 := fun (q85 : ¬Tropic.Cmp q7 q34 (Slot.t s) q19) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) q85 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 3))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ _ _ (@Tropic.Lin.radd q7 q29 q27 _
               (@Tropic.spot_intro q7 q29 15 q27 11 rfl rfl) q19 _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) _ _ q84 (@Tropic.Op.subRow q7 _ q19))) _ q89 :);
               (Tropic.Lin.finish q7 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 11 16)) q84 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 3)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))))) q90 0
                  (@Tropic.checked q7 q29 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q43 _) (@Slot.t_pos s)) :)
             have q95 := fun (q93 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q43 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q93)
             have q96 := Tropic.Mag.weak _ _ _ _ _ _ q84 _ _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) (Classical.byContradiction q92) q95 (Tropic.Mag.twoMark q7 q22)
             have q97 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q35 _ q96)
             have q102 := fun (q83 : ¬Tropic.Cmp q7 q8 (Slot.t s) q10) => have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ q84 q83 q18 _ q97 (@Tropic.checked q7 q29 _ 11 rfl rfl) :);
               have q99 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q61) q67 :); have q100 := (Tropic.Mag.joinOut _ _ _ _ q99 (@Tropic.Mag.forceOut q7 q29 q22 q14 q10 _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) q15 _
               (@Tropic.spot_intro q7 q29 8 q15 11 rfl rfl) q16 q18 _ (@Tropic.Mag.weak q7 q29 q22 q17 q15 _ (@Tropic.spot_intro q7 q29 8 q15 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) (And.left q13)
               (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rightMark q7 q22 _ q17 q23)) (@Tropic.checked q7 q29 _ 11 rfl rfl)) :); have q101 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q100 q74) q80 :);
               (Tropic.Mag.finish _ _ q101 :)
             have q103 := @And.intro (Scale.Mod q4 q12) (Scale.Mod q4 (Slot.t s)) (Classical.byContradiction q82) (Classical.byContradiction q102)
             have q107 := Tropic.spot_intro q7 q29 18 (HB.b (Slot.I s)) 11 rfl rfl
             have q108 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q29 17 q28 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) _ _ q107 (Tropic.Op.subRow q7 (HB.b (Slot.I s)) q19)
             have q109 := Tropic.Lin.rzPlus _ _ _ q108 _ (@Tropic.Lin.rzNeg q7 q29 _ (@Tropic.Lin.radd q7 q29 _ _ (@Tropic.spot_intro q7 q29 19 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q29 1 q9 11 rfl rfl) _ _ q107
               (@Tropic.Op.subRow q7 _ q9)))
             have q112 := @Iff.mp _ (Tropic.Good q7 true true q28) (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q19) (@And.left _ _ hs)
             have q113 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q29 17 q28 11 rfl rfl) q112
             have q116 := fun (q114 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I s)) q9)) => Iff.mp (Tropic.Op.ltNot q7 q9 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q9)
               (@Tropic.Step.sign_cover q7 _ q114))
             have q117 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q29 19 _ 11 rfl rfl) (Classical.byContradiction q116)
             have q118 := Tropic.Lin.plus q7 q29 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))) q113 (Tropic.Pack.spot (Nat.pow 11 19)) q117
             have q120 := fun (q106 : ¬Tropic.Cmp q7 q34 q9 q19) => have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) q106 :); have q111 := (Tropic.Lin.plus _ _ _ _ _
               (Tropic.Lin.ofZero _ _ true q9 _ q109) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q110 :);
               (Tropic.Lin.finish q7 q29 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q29 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 17)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 19)) (Tropic.Pack.spot
                  (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))) (Tropic.Pack.spot
                  (Nat.pow 11 19)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q118) 0 (@Tropic.checked q7 q29 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q43 q9) (HB.a_pos (Slot.I s))) :)
             have q125 := fun (q121 : Tropic.Good q7 false false q9) => have q122 := (Iff.mpr (Tropic.Step.inv_good q7 q9 q12 rfl false false) q121 :); have q123 := (Iff.mp (Tropic.Step.inv_good q7 q9 q12 rfl true true)
               (Tropic.Step.of_zero q7 q12 true q122) :); (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q43 q9) (HB.a_pos (Slot.I s)) q123 :)
             have q126 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q19 11 rfl rfl) (Classical.byContradiction q120) q125 (Tropic.Mag.twoMark q7 q22)
             have q127 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q35 _ q126)
             have q132 := fun (q1 : ¬Slot.Mod q4 s) => have q105 := (fun (q5 : Tropic.Cmp q7 q8 q9 q10) => q1 (@And.intro (Scale.Mod q4 (Slot.a s)) _ q5 q103) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q105 q18 _ q127 (@Tropic.checked q7 q29 _ 11 rfl rfl) :); have q129 := (Tropic.Mag.joinOut _ _ _ _
               (Tropic.Mag.joinOut _ _ _ _ q128 q61) q67 :); have q130 := (Tropic.Mag.joinOut _ _ _ _ q129 (@Tropic.Mag.forceOut q7 q29 q22 q14 q10 _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) q15 _
               (@Tropic.spot_intro q7 q29 8 q15 11 rfl rfl) q16 q18 _ (@Tropic.Mag.weak q7 q29 q22 q17 q15 _ (@Tropic.spot_intro q7 q29 8 q15 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) (And.left q13)
               (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rightMark q7 q22 _ q17 q23)) (@Tropic.checked q7 q29 _ 11 rfl rfl)) :); have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q74) q80 :);
               (Tropic.Mag.finish _ _ q131 :)
             exact Classical.byContradiction q132)
  radial ht := z.rad_on (hs.mono ht.le)
  comm ht := z.res_rad hs ht.le
  surj ht := z.res_surj hs ht.le
  rank ht := by
    rw [z.rad_rank_mass hs ht.cell,ht.muOn]
    exact (z.dim_V_mass (hs.mono ht.le).mu).symm
  preserves ht := (u.res hs ht.le).le
  dim ht := u.dim_restrict (hs.mono ht.le).mu

variable {p} (hp : z.Has p)
include hp

set_option maxHeartbeats 4000000 in
theorem hot {m} (hm : z.Valid m) :
    Reed s (fun t => z.resY s t p m) (fun t => z.radY t p m)
      (fun t => z.knot U t p m) (z.B * z.mass U) where
  mod := by (set_option backward.isDefEq.respectTransparency false in
             let q2 := z.toParams
             let q3 := q2.toSettings
             let q4 := q3.G
             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
             let q8 := Scale.v q4
             let q9 := HB.a (Slot.I s)
             let q10 := Tropic.Step.one q7
             let q12 := (Slot.a s)⁻¹
             let q13 := Scale.v q3.u
             let q14 := q3.bar
             have q15 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q14 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
             let q16 := Scale.v q3.r
             have q17 := Tropic.Step.cmp_link q7 q16 q14 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q15)
             let q18 := Params.slotCap q2
             let q19 := Params.floorWide q2
             let q20 := Scale.v (Params.d q2)
             let q21 := Scale.v q3.h
             let q22 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q18) q19) q20) q16) q21
             have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q22)
             have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
             have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
             let q26 := Tropic.Op.sub q7 q12 q18
             let q27 := Tropic.Op.sub q7 (Slot.t s) q18
             let q28 := Tropic.Op.sub q7 (HB.b (Slot.I s)) q18
             let q29 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q18) (Tropic.fork q7 3
                                                (fun h => q18) fun h => q19))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q19) fun h => q20) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q20) (Tropic.fork q7 8
                                                (fun h => q14) fun h => q21)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q21) fun h => q8) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 q8)
               (Tropic.fork q7 13 (fun h => q26) fun h => q12))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q27) fun h => Slot.t s) (Tropic.fork q7 17 (fun h => q28) (Tropic.fork q7 18 (fun h => HB.b (Slot.I s)) fun h =>
               Tropic.Op.sub q7 (HB.b (Slot.I s)) q9)))) }
             have q30 := Tropic.spot_intro q7 q29 2 (Tropic.Step.cost q7 q18) 11 rfl rfl
             have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q10 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q30 q25)
             have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q18 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
             let q33 := Tropic.Step.two q7
             have q34 := Tropic.Mag.weak q7 q29 q22 q33 q18 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) (Tropic.Step.cost q7 q18) (Tropic.Pack.spot (Nat.pow 11 2)) q30 (Tropic.Step.cost_lb q7 q18)
               (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q7 q22)
             have q37 := @Iff.mp _ (Tropic.Good q7 true true q26) (Tropic.Op.leSub q7 q12 q18) (@And.left _ _ (@And.right _ _ hs))
             have q38 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q29 13 q26 11 rfl rfl) q37
             let q42 := Tropic.Step.zero q7
             have q44 := fun (q41 : Tropic.Good q7 true true q12) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q42 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q9 q12 rfl _ _) q41)
             have q46 := fun (q35 : ¬Tropic.Cmp q7 q33 q12 q18) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 3))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ q12 _ (@Tropic.Lin.radd q7 q29 q26 _
               (@Tropic.spot_intro q7 q29 13 q26 11 rfl rfl) q18 _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) q12 _ (Tropic.spot_intro q7 q29 14 q12 11 rfl rfl) (@Tropic.Op.subRow q7 q12 q18))) _ q39 :);
               (Tropic.Lin.finish q7 q29 true q12 true (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.spot_intro q7 q29 14 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13))
                  (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))))) q40 0
                  (@Tropic.checked q7 q29 _ 11 rfl rfl) q44 :)
             have q49 := fun (q47 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q42 q9) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q9 q12 rfl _ _)
               (@Tropic.Step.of_zero q7 q12 _ q47))
             have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 14 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) (Classical.byContradiction q46) q49 (Tropic.Mag.twoMark q7 q22)
             have q51 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q34 _ q50)
             have q53 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q19 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
             have q54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl)
             have q55 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ q19 q24)
             have q56 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
             have q57 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 4 q19 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 5 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.twoMark q7 q22)
             have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q54) _ (Tropic.Mag.plus _ _ _ _ q55 _ q57)
             have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 4 q19 11 rfl rfl) q53 q17 _ q58 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q60 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q20 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
             have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q54) _ (@Tropic.Mag.plus q7 q29 q22 _ (@Tropic.Mag.marked q7 q29 q22 q20 _ (@Tropic.spot_intro q7 q29 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ q20
               (Tropic.Mag.leftMark _ _ _ _ q23))) _ (@Tropic.Mag.weak q7 q29 q22 q33 q20 _ (Tropic.spot_intro q7 q29 6 q20 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 7 _ 11 rfl rfl) (@Tropic.Step.cost_lb q7 q20)
               (@Tropic.Step.cmp_z q7 q19 q20 q10 q60) (Tropic.Mag.twoMark q7 q22)))
             have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q20 11 rfl rfl) q60 q17 _ q61 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 8 q14 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q15)
               (@Tropic.Mag.rightMark q7 q22 _ q16 q23)
             have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 8 q14 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q17 _ q64
               (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q66 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
             have q67 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q21 q10) (@Iff.refl _) (And.left (And.right q66))
             have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q54) _ (@Tropic.Mag.plus q7 q29 q22 _ (@Tropic.Mag.marked q7 q29 q22 q21 _ (@Tropic.spot_intro q7 q29 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ q21
               (Tropic.Mag.rootMark q7 q22))) _ (@Tropic.Mag.weak q7 q29 q22 q33 q21 _ (Tropic.spot_intro q7 q29 9 q21 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 10 _ 11 rfl rfl) (@Tropic.Step.cost_lb q7 q21)
               (@Tropic.Step.cmp_z q7 q16 q21 q10 q67) (Tropic.Mag.twoMark q7 q22)))
             have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q21 11 rfl rfl) q67 q17 _ q68 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q71 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
             have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q29 12 _ 11 rfl rfl) q71
             have q73 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q8 q10) (@Iff.refl _) (@And.right _ _ (And.right q66))
             have q74 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q29 11 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q7 q22)
             have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q54) _ (Tropic.Mag.plus _ _ _ _ q72 _ q74)
             have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 11 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q66))) q17 _ q75
               (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q78 := fun (q11 : ¬Tropic.Cmp q7 q8 q12 q10) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 14 q12 11 rfl rfl) q11 q17 _ q51
               (@Tropic.checked q7 q29 _ 11 rfl rfl) :); have q63 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q59) q62 :); have q70 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q65) q69 :);
               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q76) :)
             let q80 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q20 q16) q21) q8) q18) q19
             have q81 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q80)
             have q82 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q81)
             have q83 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q82)
             have q84 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 8 q14 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q15) q83
             have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 8 q14 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q17 _ q84
               (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q54) _ (@Tropic.Mag.plus q7 q29 q80 _ (@Tropic.Mag.marked q7 q29 q80 q21 _ (@Tropic.spot_intro q7 q29 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q80 _ q21 q82)) _
               (@Tropic.Mag.weak q7 q29 q80 q33 q21 _ (Tropic.spot_intro q7 q29 9 q21 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 10 _ 11 rfl rfl) (@Tropic.Step.cost_lb q7 q21) (@Tropic.Step.cmp_z q7 q16 q21 q10 q67)
               (@Tropic.Mag.twoMark q7 q80)))
             have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 9 q21 11 rfl rfl) q67 q17 _ q86 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q54) _ (@Tropic.Mag.plus q7 q29 q80 _ (@Tropic.Mag.marked q7 q29 q80 q8 _ (@Tropic.spot_intro q7 q29 12 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q80 _ q8
               (Tropic.Mag.leftMark _ _ _ _ q81))) _ (@Tropic.Mag.weak q7 q29 q80 q33 q8 _ (Tropic.spot_intro q7 q29 11 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q8)
               (Tropic.Step.cmp_z _ _ _ _ q73) (@Tropic.Mag.twoMark q7 q80)))
             have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 11 q8 11 rfl rfl) q73 q17 _ q88 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q90 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q87) q89
             have q91 := Tropic.spot_intro q7 q29 16 (Slot.t s) 11 rfl rfl
             have q92 := Tropic.Mag.marked _ _ _ _ _ q30 (@Tropic.Mag.rightMark q7 q80 _ q18 q81)
             have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q54) _ q92
             have q96 := @Iff.mp _ (Tropic.Good q7 true true q27) (Tropic.Op.leSub q7 (Slot.t s) q18) (@And.right _ _ (@And.right _ _ hs))
             have q97 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q29 15 q27 11 rfl rfl) q96
             have q101 := fun (q94 : ¬Tropic.Cmp q7 q33 (Slot.t s) q18) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) q94 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 3))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q29 _ _ _ (@Tropic.Lin.radd q7 q29 q27 _
               (@Tropic.spot_intro q7 q29 15 q27 11 rfl rfl) q18 _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) _ _ q91 (@Tropic.Op.subRow q7 _ q18))) _ q98 :);
               (Tropic.Lin.finish q7 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 11 16)) q91 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 3)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))))) q99 0
                  (@Tropic.checked q7 q29 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q42 _) (@Slot.t_pos s)) :)
             have q104 := fun (q102 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q42 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q102)
             have q105 := Tropic.Mag.weak _ _ _ _ _ _ q91 _ _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) (Classical.byContradiction q101) q104 (Tropic.Mag.twoMark q7 q80)
             have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q29 q80 q33 q18 _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q7 q18) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q7 q80)) _ q105
             have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q54) _ (@Tropic.Mag.plus q7 q29 q80 _ (@Tropic.Mag.marked q7 q29 q80 q19 _ (@Tropic.spot_intro q7 q29 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q80 _ q19
               (Tropic.Mag.rootMark q7 q80))) _ (@Tropic.Mag.weak q7 q29 q80 q33 q19 _ (Tropic.spot_intro q7 q29 4 q19 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 5 _ 11 rfl rfl) (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q56)
               (Tropic.Mag.twoMark q7 q80)))
             have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 4 q19 11 rfl rfl) q53 q17 _ q108 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q111 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q80 _ q54) _ (@Tropic.Mag.plus q7 q29 q80 _ (@Tropic.Mag.marked q7 q29 q80 q20 _ (@Tropic.spot_intro q7 q29 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q7 q80 q20 q16
               (Tropic.Mag.leftMark _ _ _ _ q82))) _ (@Tropic.Mag.weak q7 q29 q80 q33 q20 _ (Tropic.spot_intro q7 q29 6 q20 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q29 7 _ 11 rfl rfl) (@Tropic.Step.cost_lb q7 q20)
               (@Tropic.Step.cmp_z q7 q19 q20 q10 q60) (Tropic.Mag.twoMark q7 q80)))
             have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 6 q20 11 rfl rfl) q60 q17 _ q111 (@Tropic.checked q7 q29 _ 11 rfl rfl)
             have q114 := fun (q79 : ¬Tropic.Cmp q7 q8 (Slot.t s) q10) => have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q29 0 q10 11 rfl rfl) _ _ q91 q79 q17 _ (Tropic.Mag.plus _ _ _ _ q93 _ q106)
               (@Tropic.checked q7 q29 _ 11 rfl rfl) :); have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q107) q109 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q112) :)
             have q115 := @And.intro (Scale.Mod q4 q12) (Scale.Mod q4 (Slot.t s)) (Classical.byContradiction q78) (Classical.byContradiction q114)
             have q119 := Tropic.spot_intro q7 q29 18 (HB.b (Slot.I s)) 11 rfl rfl
             have q120 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q29 17 q28 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) _ _ q119 (Tropic.Op.subRow q7 (HB.b (Slot.I s)) q18)
             have q121 := Tropic.Lin.rzPlus _ _ _ q120 _ (@Tropic.Lin.rzNeg q7 q29 _ (@Tropic.Lin.radd q7 q29 _ _ (@Tropic.spot_intro q7 q29 19 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q29 1 q9 11 rfl rfl) _ _ q119
               (@Tropic.Op.subRow q7 _ q9)))
             have q124 := @Iff.mp _ (Tropic.Good q7 true true q28) (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q18) (@And.left _ _ hs)
             have q125 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q29 17 q28 11 rfl rfl) q124
             have q128 := fun (q126 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I s)) q9)) => Iff.mp (Tropic.Op.ltNot q7 q9 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q9)
               (@Tropic.Step.sign_cover q7 _ q126))
             have q129 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q29 19 _ 11 rfl rfl) (Classical.byContradiction q128)
             have q130 := Tropic.Lin.plus q7 q29 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))) q125 (Tropic.Pack.spot (Nat.pow 11 19)) q129
             have q132 := fun (q118 : ¬Tropic.Cmp q7 q33 q9 q18) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) q118 :); have q123 := (Tropic.Lin.plus _ _ _ _ _
               (Tropic.Lin.ofZero _ _ true q9 _ q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q122 :);
               (Tropic.Lin.finish q7 q29 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q29 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 17)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 19)) (Tropic.Pack.spot
                  (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))) (Tropic.Pack.spot
                  (Nat.pow 11 19)))) (Tropic.Lin.plus _ _ _ _ _ q123 _ q130) 0 (@Tropic.checked q7 q29 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q42 q9) (HB.a_pos (Slot.I s))) :)
             have q137 := fun (q133 : Tropic.Good q7 false false q9) => have q134 := (Iff.mpr (Tropic.Step.inv_good q7 q9 q12 rfl false false) q133 :); have q135 := (Iff.mp (Tropic.Step.inv_good q7 q9 q12 rfl true true)
               (Tropic.Step.of_zero q7 q12 true q134) :); (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q42 q9) (HB.a_pos (Slot.I s)) q135 :)
             have q138 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q29 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q29 3 q18 11 rfl rfl) (Classical.byContradiction q132) q137 (Tropic.Mag.twoMark q7 q22)
             have q139 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q34 _ q138)
             have q144 := fun (q1 : ¬Slot.Mod q4 s) => have q117 := (fun (q5 : Tropic.Cmp q7 q8 q9 q10) => q1 (@And.intro (Scale.Mod q4 (Slot.a s)) _ q5 q115) :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q117 q17 _ q139 (@Tropic.checked q7 q29 _ 11 rfl rfl) :); have q141 := (Tropic.Mag.joinOut _ _ _ _
               (Tropic.Mag.joinOut _ _ _ _ q140 q59) q62 :); have q142 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q141 q65) q69 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q76) :)
             exact Classical.byContradiction q144)
  radial ht := z.radY_on (hs.mono ht.le) hp hm
  comm ht := z.resY_radY hs ht.le hp hm
  surj ht := z.resY_surj_thick hs ht.le hp hm ht.t
  rank ht := by
    rw [Hom.rank,z.radY_rank_mass hs hp hm ht.cell,ht.muOn,
      (z.free_Y_mass (hs.mono ht.le) hp hm).dim]
  preserves ht := u.resY hs hp ht.le hm
  dim ht := by rw [(u.free_knot (hs.mono ht.le) hp _).dim,mul_assoc]

set_option maxHeartbeats 4000000 in
theorem res_canon {t} (ht : t ≤ s) :
    (z.resY s t p .canon).image (z.knot U s p .canon) = z.knot U t p .canon := by
  have i := hs.mono ht
  rw [← u.ey_eq hs hp z.wide_floor.width (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toParams
                                              let q3 := q2.toSettings
                                              let q4 := Scale.v q3.sharp
                                              let q5 := Slot.t s * HPrime.log p
                                              let q6 := Params.floorWide q2
                                              have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                              let q10 := Tropic.Step.two q9
                                              let q11 := Tropic.Step.one q9
                                              let q12 := Tropic.Op.sub q9 q6 q11
                                              let q13 := q5 - q6
                                              let q14 := max q13 0
                                              let q15 := Tropic.Step.zero q9
                                              let q16 := Tropic.Op.sub q9 q14 q15
                                              have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q18 := Tropic.Op.inv q9 2
                                              let q19 := Params.slotCap q2
                                              let q20 := Tropic.Op.sub q9 (Slot.t s) q19
                                              let q21 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                              let q22 := Tropic.Op.sub q9 q21 (HPrime.log p)
                                              let q23 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q16) fun h => q15) (Tropic.fork q9 2 (fun h => q14) fun h =>
                                                                                 q13)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q6) fun h => q5) (Tropic.fork q9 6 (fun h => Tropic.Op.sub q9 q14 q13) fun h => q18))) (Tropic.fork q9 11
                                                (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q11) fun h => q12) (Tropic.fork q9 10 (fun h => q20) fun h => q19)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Slot.t s) fun h =>
                                                HPrime.log p) (Tropic.fork q9 14 (fun h => Tropic.Step.cost q9 q19) (Tropic.fork q9 15 (fun h => q21) fun h => q22)))) }
                                              have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl)
                                                (Tropic.Op.subRow q9 q5 q6)
                                              have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q23 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl)
                                                (Tropic.Op.subRow q9 q14 q13)
                                              have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
                                              have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                              have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _ q27
                                              have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 q12 _ (@Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) q11 _
                                                (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 q11)))
                                              have q30 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q29)
                                              have q32 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q6 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                              let q33 := Scale.v q3.u
                                              let q34 := q3.bar
                                              have q35 := @Iff.mp _ (¬Tropic.Cmp q9 q33 q34 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                              have q36 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q34 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                              have q37 := Tropic.spot_intro q9 q23 12 (Slot.t s) 19 rfl rfl
                                              have q38 := Tropic.spot_intro q9 q23 13 (HPrime.log p) 19 rfl rfl
                                              have q41 := fun (q39 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q15 (Slot.t s)) (Slot.t_pos s)
                                                (Tropic.Step.of_zero q9 (Slot.t s) true q39)
                                              have q43 := Tropic.Op.scaleMul _ _ _ q21 _ _ (Tropic.Op.divRow q9 q11 2) (Tropic.Op.oneRow q9)
                                              have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q23 15 q21 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) _ _ q43
                                              have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 16 q22 19 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro q9 q23 15 q21 19 rfl rfl) (Tropic.Op.subRow q9 q21 (HPrime.log p))
                                              have q46 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45)
                                              have q47 := @Iff.mp _ (Tropic.Good q9 true true q22) (Tropic.Op.leSub q9 q21 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                              have q48 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q23 16 q22 19 rfl rfl) q47
                                              have q51 := fun (q42 : ¬Tropic.Promo q9 true q18 (HPrime.log p)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) q48 :);
                                                (Tropic.Lin.finish q9 q23 true q18 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16))
                                                   (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q27) :)
                                              have q52 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51)
                                              have q55 := fun (q53 : Tropic.Good q9 false false q18) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.of_zero _ _ true q53)
                                              have q56 := Tropic.Step.prod_nz q9 (Slot.t s) (HPrime.log p) q5 rfl q41 (Tropic.Step.cmp_link _ q10 _ _ q52 q55)
                                              have q57 := Tropic.Mag.ofMul _ _ _ _ q37 _ _ q38 _ _ (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl) rfl q56
                                              let q58 := Tropic.Mag.join q9 q19 q33
                                              have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q58)
                                              have q60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q23 14 _ 19 rfl rfl) q59
                                              have q61 := @Iff.mp _ (¬Tropic.Cmp q9 q33 q19 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                              have q62 := Tropic.spot_intro q9 q23 14 (Tropic.Step.cost q9 q19) 19 rfl rfl
                                              have q63 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q9 q58)
                                              have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q57) _ (Tropic.Mag.plus _ _ _ _ q60 _ q63)
                                              have q65 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q58)
                                              have q66 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q52 q55) q65
                                              have q68 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q9 q23 _ q28 _ (@Tropic.Lin.radd q9 q23 q12 _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) q11 _
                                                (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 q11)))
                                              have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) q61 q36 _ (@Tropic.Mag.plus q9 q23 q58 _
                                                (@Tropic.Mag.ofUnit q9 q23 q58 _ (@Tropic.Mag.ofOne q9 q23 _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q60 _ q63)) (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                              have q74 := fun (q69 : Tropic.Cmp q9 q10 q6 q18) => have q70 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.plus q9 q23 q58 _ (@Tropic.Mag.weak q9 q23 q58 q10 q18 _
                                                (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) _ _ q38 q52 q55 (Tropic.Mag.twoMark q9 q58)) _ (@Tropic.Mag.weak q9 q23 q58 q10 q6 _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) q18 _
                                                (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) q69 (@Tropic.Step.cmp_z q9 q19 q6 q11 q32) (Tropic.Mag.twoMark q9 q58))) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) q32 q36 _ q70 (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q72) :)
                                              have q75 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) q74
                                              have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q75 2
                                              have q80 := fun (q67 : ¬Tropic.Cmp q9 q10 q6 q12) => have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) q67 :);
                                                have q78 := (Tropic.Lin.plus _ _ _ _ _ q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q77 :);
                                                (Tropic.Lin.finish q9 q23 false q6 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 19 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                                   (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) 2)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q78) 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q32) :)
                                              have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q32)
                                                (Tropic.Mag.twoMark q9 q58)
                                              have q85 := fun (q82 : Tropic.Good q9 false false q12) => have q83 := (@Iff.mpr _ (Tropic.Good q9 true true q12) (Tropic.Op.leSub q9 q6 q11) (Tropic.Step.of_zero _ _ true q82) :);
                                                (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q9 q11 q6) (And.left (Params.gaps_floorWide q2)) q83 :)
                                              have q89 := @Iff.mp _ (Tropic.Good q9 true true q20) (Tropic.Op.leSub q9 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ hs))
                                              have q90 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q9 q23 10 q20 19 rfl rfl) q89
                                              have q94 := fun (q87 : ¬Tropic.Promo q9 true (Slot.t s) q19) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) q87 :);
                                                have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q90 :);
                                                have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q23 _ _ _ (@Tropic.Lin.radd q9 q23 q20 _ (@Tropic.spot_intro q9 q23 10 q20 19 rfl rfl) q19 _
                                                (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) _ _ q37 (@Tropic.Op.subRow q9 _ q19))) _ q91 :);
                                                (Tropic.Lin.finish q9 q23 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 19 12)) q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot
                                                   (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 19 10))))) q92 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q15 (Slot.t s)) (Slot.t_pos s)) :)
                                              have q95 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94)
                                              have q96 := Tropic.Mag.weak _ _ _ q10 _ _ q37 _ _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) q95 q41 (Tropic.Mag.twoMark q9 q58)
                                              have q100 := fun (q31 : Tropic.Cmp q9 q10 q12 q5) => have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl) q31 q85
                                                (Tropic.Mag.twoMark q9 q58) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q81) _ (Tropic.Mag.plus _ _ _ _ q86 _ q96) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) q32 q36 _ (Tropic.Mag.plus _ _ _ _ q64 _ q97) (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q72) :)
                                              have q101 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl) q100
                                              have q102 := Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q101
                                              have q105 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 q16 _ (@Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) q15 _
                                                (@Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) q14 _ (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl) (@Tropic.Op.subRow q9 q14 q15)))
                                              have q106 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                              have q107 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) q106
                                              have q108 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) (Tropic.Op.maxY q9 q13 q15)
                                              have q109 := Tropic.Lin.plus q9 q23 true q14 (Tropic.Pack.spot (Nat.pow 19 1)) q107 (Tropic.Pack.spot (Nat.pow 19 0)) q108
                                              have q111 := fun (q104 : ¬Tropic.Good q9 true false q14) => Tropic.Lin.finish q9 q23 true q14 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q109) 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) q104
                                              have q113 := fun (q103 : Tropic.Promo q9 false q12 q14) => Tropic.Step.promo_sign _ _ _ _ q103 (Classical.byContradiction q111)
                                              have q114 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl) q113
                                              have q117 := fun (q115 : ¬Tropic.Good q9 true false q18) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.sign_cover _ _ q115)
                                              have q118 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) (Classical.byContradiction q117)
                                              have q119 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q118 2
                                              have q125 := fun (q123 : Tropic.Good q9 true true q12) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q9 q11 q6) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q9 q6 q11) q123)
                                              have q127 := fun (q7 : ¬Tropic.Cmp q9 q10 q12 (Tropic.Op.sub q9 q14 q13)) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q23 6 _ 19 rfl rfl) q7 :);
                                                have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q120 _ q119 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                (Nat.pow 19 2)) q114 _ q121 :); (Tropic.Lin.finish q9 q23 true q12 true (Tropic.Pack.spot (Nat.pow 19 9)) (@Tropic.spot_intro q9 _ 9 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                                   (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                                                   (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1)))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 19 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q122) 0
                                                                                   (@Tropic.checked q9 q23 _ 19 rfl rfl) q125 :)
                                              have q128 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q85
                                              have q129 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q9 q13 q15 q128)
                                              have q130 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) q129
                                              have q131 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                              have q132 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) q131
                                              have q133 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q130
                                              have q134 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl)
                                                (Tropic.Op.subRow q9 q14 q15)
                                              have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q134) _ q133
                                              have q143 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q138 := (fun (q137 : ¬Tropic.Cmp q9 q4 q11 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q137) :); have q141 := (fun
                                                (q136 : Tropic.Good q9 true true q14) => have q139 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q111) q136 :); (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q138) q36 q139 :) :); (Tropic.Lin.finish q9 q23 true q14 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 19 0))))) q135 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) q141 :)
                                              exact Classical.byContradiction q143)), ← Hom.image_comp,
    z.resY_ey hs ht hp z.wide_floor.width,u.ey_eq i hp z.wide_floor.width (by (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 := z.toParams
                                                                               let q3 := q2.toSettings
                                                                               let q4 := Scale.v q3.sharp
                                                                               let q5 := Slot.t t * HPrime.log p
                                                                               let q6 := Params.floorWide q2
                                                                               have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                               let q10 := Tropic.Step.two q9
                                                                               let q11 := Tropic.Step.one q9
                                                                               let q12 := Tropic.Op.sub q9 q6 q11
                                                                               let q13 := q5 - q6
                                                                               let q14 := max q13 0
                                                                               let q15 := Tropic.Step.zero q9
                                                                               let q16 := Tropic.Op.sub q9 q14 q15
                                                                               have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                               let q18 := Tropic.Op.inv q9 2
                                                                               let q19 := Params.slotCap q2
                                                                               let q20 := Tropic.Op.sub q9 (Slot.t t) q19
                                                                               let q21 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                               let q22 := Tropic.Op.sub q9 q21 (HPrime.log p)
                                                                               let q23 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q16) fun h => q15)
                                                                                                                  (Tropic.fork q9 2 (fun h => q14) fun h => q13)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q6) fun h => q5)
                                                                                                                  (Tropic.fork q9 6 (fun h => Tropic.Op.sub q9 q14 q13) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8
                                                                                 (fun h => q11) fun h => q12) (Tropic.fork q9 10 (fun h => q20) fun h => q19)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Slot.t t) fun h => HPrime.log p)
                                                                                 (Tropic.fork q9 14 (fun h => Tropic.Step.cost q9 q19) (Tropic.fork q9 15 (fun h => q21) fun h => q22)))) }
                                                                               have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl) (Tropic.Op.subRow q9 q5 q6)
                                                                               have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q23 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 3 q13 19 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl) (Tropic.Op.subRow q9 q14 q13)
                                                                               have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
                                                                               have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                                                               have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _ q27
                                                                               have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 q12 _
                                                                                 (@Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) q11 _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl)
                                                                                 (@Tropic.Op.subRow q9 q6 q11)))
                                                                               have q30 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q29)
                                                                               have q32 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q6 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                               let q33 := Scale.v q3.u
                                                                               let q34 := q3.bar
                                                                               have q35 := @Iff.mp _ (¬Tropic.Cmp q9 q33 q34 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                               have q36 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q34 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                               have q37 := Tropic.spot_intro q9 q23 12 (Slot.t t) 19 rfl rfl
                                                                               have q38 := Tropic.spot_intro q9 q23 13 (HPrime.log p) 19 rfl rfl
                                                                               have q41 := fun (q39 : Tropic.Good q9 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q15
                                                                                 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q9 (Slot.t t) true q39)
                                                                               have q43 := Tropic.Op.scaleMul _ _ _ q21 _ _ (Tropic.Op.divRow q9 q11 2) (Tropic.Op.oneRow q9)
                                                                               have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q23 15 q21 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) _ _ q43
                                                                               have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 16 q22 19 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro q9 q23 15 q21 19 rfl rfl)
                                                                                 (Tropic.Op.subRow q9 q21 (HPrime.log p))
                                                                               have q46 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45)
                                                                               have q47 := @Iff.mp _ (Tropic.Good q9 true true q22) (Tropic.Op.leSub q9 q21 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                                               have q48 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q23 16 q22 19 rfl rfl) q47
                                                                               have q51 := fun (q42 : ¬Tropic.Promo q9 true q18 (HPrime.log p)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))
                                                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) q48 :);
                                                                                 (Tropic.Lin.finish q9 q23 true q18 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 1)))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))
                                                                                    (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q27) :)
                                                                               have q52 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51)
                                                                               have q55 := fun (q53 : Tropic.Good q9 false false q18) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.of_zero _ _ true q53)
                                                                               have q56 := Tropic.Step.prod_nz q9 (Slot.t t) (HPrime.log p) q5 rfl q41 (Tropic.Step.cmp_link _ q10 _ _ q52 q55)
                                                                               have q57 := Tropic.Mag.ofMul _ _ _ _ q37 _ _ q38 _ _ (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl) rfl q56
                                                                               let q58 := Tropic.Mag.join q9 q19 q33
                                                                               have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q58)
                                                                               have q60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q23 14 _ 19 rfl rfl) q59
                                                                               have q61 := @Iff.mp _ (¬Tropic.Cmp q9 q33 q19 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                               have q62 := Tropic.spot_intro q9 q23 14 (Tropic.Step.cost q9 q19) 19 rfl rfl
                                                                               have q63 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q61)
                                                                                 (Tropic.Mag.twoMark q9 q58)
                                                                               have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q57) _ (Tropic.Mag.plus _ _ _ _ q60 _ q63)
                                                                               have q65 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q58)
                                                                               have q66 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp)
                                                                                 (Tropic.Step.cmp_link _ q10 _ _ q52 q55) q65
                                                                               have q68 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q9 q23 _ q28 _ (@Tropic.Lin.radd q9 q23 q12 _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) q11 _
                                                                                 (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 q11)))
                                                                               have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) q61 q36 _
                                                                                 (@Tropic.Mag.plus q9 q23 q58 _ (@Tropic.Mag.ofUnit q9 q23 q58 _ (@Tropic.Mag.ofOne q9 q23 _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl))) _
                                                                                 (Tropic.Mag.plus _ _ _ _ q60 _ q63)) (@Tropic.checked q9 q23 _ 19 rfl rfl)
                                                                               have q74 := fun (q69 : Tropic.Cmp q9 q10 q6 q18) => have q70 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.plus q9 q23 q58 _
                                                                                 (@Tropic.Mag.weak q9 q23 q58 q10 q18 _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) _ _ q38 q52 q55 (Tropic.Mag.twoMark q9 q58)) _
                                                                                 (@Tropic.Mag.weak q9 q23 q58 q10 q6 _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) q18 _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) q69
                                                                                 (@Tropic.Step.cmp_z q9 q19 q6 q11 q32) (Tropic.Mag.twoMark q9 q58))) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                 (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) q32 q36 _ q70 (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q72) :)
                                                                               have q75 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) q74
                                                                               have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q75 2
                                                                               have q80 := fun (q67 : ¬Tropic.Cmp q9 q10 q6 q12) => have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) q67 :);
                                                                                 have q78 := (Tropic.Lin.plus _ _ _ _ _ q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q77 :);
                                                                                 (Tropic.Lin.finish q9 q23 false q6 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1)))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q78) 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q32) :)
                                                                               have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl)
                                                                                 (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q9 q58)
                                                                               have q85 := fun (q82 : Tropic.Good q9 false false q12) => have q83 := (@Iff.mpr _ (Tropic.Good q9 true true q12) (Tropic.Op.leSub q9 q6 q11)
                                                                                 (Tropic.Step.of_zero _ _ true q82) :); (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q9 q11 q6) (And.left (Params.gaps_floorWide q2)) q83 :)
                                                                               have q89 := @Iff.mp _ (Tropic.Good q9 true true q20) (Tropic.Op.leSub q9 (Slot.t t) q19) (@And.right _ _ (@And.right _ _ i))
                                                                               have q90 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q9 q23 10 q20 19 rfl rfl) q89
                                                                               have q94 := fun (q87 : ¬Tropic.Promo q9 true (Slot.t t) q19) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                 (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) q87 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q88
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q23 _ _ _
                                                                                 (@Tropic.Lin.radd q9 q23 q20 _ (@Tropic.spot_intro q9 q23 10 q20 19 rfl rfl) q19 _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) _ _ q37
                                                                                 (@Tropic.Op.subRow q9 _ q19))) _ q91 :); (Tropic.Lin.finish q9 q23 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 19 12)) q37 (Tropic.Pack.plus
                                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11)))
                                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                             (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q92 0
                                                                                                                             (@Tropic.checked q9 q23 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q15 (Slot.t t)) (Slot.t_pos t)) :)
                                                                               have q95 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94)
                                                                               have q96 := Tropic.Mag.weak _ _ _ q10 _ _ q37 _ _ (Tropic.spot_intro q9 q23 11 q19 19 rfl rfl) q95 q41 (Tropic.Mag.twoMark q9 q58)
                                                                               have q100 := fun (q31 : Tropic.Cmp q9 q10 q12 q5) => have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 9 q12 19 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl) q31 q85 (Tropic.Mag.twoMark q9 q58) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q81) _
                                                                                 (Tropic.Mag.plus _ _ _ _ q86 _ q96) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 8 q11 19 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q9 q23 4 q6 19 rfl rfl) q32 q36 _ (Tropic.Mag.plus _ _ _ _ q64 _ q97) (@Tropic.checked q9 q23 _ 19 rfl rfl) :);
                                                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q72) :)
                                                                               have q101 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q23 5 q5 19 rfl rfl) q100
                                                                               have q102 := Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q101
                                                                               have q105 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 q16 _ (@Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) q15 _
                                                                                 (@Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) q14 _ (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl) (@Tropic.Op.subRow q9 q14 q15)))
                                                                               have q106 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                               have q107 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) q106
                                                                               have q108 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) (Tropic.Op.maxY q9 q13 q15)
                                                                               have q109 := Tropic.Lin.plus q9 q23 true q14 (Tropic.Pack.spot (Nat.pow 19 1)) q107 (Tropic.Pack.spot (Nat.pow 19 0)) q108
                                                                               have q111 := fun (q104 : ¬Tropic.Good q9 true false q14) => Tropic.Lin.finish q9 q23 true q14 false (Tropic.Pack.spot (Nat.pow 19 2))
                                                                                 (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                                                 (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot
                                                                                 (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q109) 0 (@Tropic.checked q9 q23 _ 19 rfl rfl) q104
                                                                               have q113 := fun (q103 : Tropic.Promo q9 false q12 q14) => Tropic.Step.promo_sign _ _ _ _ q103 (Classical.byContradiction q111)
                                                                               have q114 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl) q113
                                                                               have q117 := fun (q115 : ¬Tropic.Good q9 true false q18) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.sign_cover _ _ q115)
                                                                               have q118 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q23 7 q18 19 rfl rfl) (Classical.byContradiction q117)
                                                                               have q119 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q118 2
                                                                               have q125 := fun (q123 : Tropic.Good q9 true true q12) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q9 q11 q6) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                                                 (Tropic.Op.leSub q9 q6 q11) q123)
                                                                               have q127 := fun (q7 : ¬Tropic.Cmp q9 q10 q12 (Tropic.Op.sub q9 q14 q13)) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                 (@Tropic.spot_intro q9 q23 6 _ 19 rfl rfl) q7 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q120 _ q119 :);
                                                                                 have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q114 _ q121 :);
                                                                                 (Tropic.Lin.finish q9 q23 true q12 true (Tropic.Pack.spot (Nat.pow 19 9)) (@Tropic.spot_intro q9 _ 9 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                                    (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                                                    (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1)))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 19 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q122) 0
                                                                                    (@Tropic.checked q9 q23 _ 19 rfl rfl) q125 :)
                                                                               have q128 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q127) q85
                                                                               have q129 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q9 q13 q15 q128)
                                                                               have q130 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) q129
                                                                               have q131 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                               have q132 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) q131
                                                                               have q133 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q130
                                                                               have q134 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 0 q16 19 rfl rfl) _ _ (Tropic.spot_intro q9 q23 1 q15 19 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q9 q23 2 q14 19 rfl rfl) (Tropic.Op.subRow q9 q14 q15)
                                                                               have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q134) _ q133
                                                                               have q143 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q138 := (fun (q137 : ¬Tropic.Cmp q9 q4 q11 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q137) :); have q141 := (fun
                                                                                 (q136 : Tropic.Good q9 true true q14) => have q139 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q111) q136 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                 (Classical.byContradiction q138) q36 q139 :) :);
                                                                                 (Tropic.Lin.finish q9 q23 true q14 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) q135 0
                                                                                    (@Tropic.checked q9 q23 _ 19 rfl rfl) q141 :)
                                                                               exact Classical.byContradiction q143))]

end Sync

end OAI.NumberTheory.RankCircuits.Square
