-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.DegreePi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {I : NSA.Obj.{0}} [G.Small I]
  {A B : I → C.Obj} {A' B' : I → HPrime → H.Obj}
  {α : ∀ i, W.Bundle (A i) (A' i)} {β : ∀ i, W.Bundle (B i) (B' i)}

open IPred

open Classical in
private theorem sum_plus (f : I → (X ⟶ₕ Y)) {s : IPred I} {i : I} (hi : i ∉ s)
    (hf : Legal f) :
    (∑ₕ j, if j ∈ plus i s then f j else 0) =
      (∑ₕ j, if j ∈ s then f j else 0) + f i := by
  have h := Hom.sum_add (hf := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) a)) (Plot.app (hf J) a) (legal_auto 0 J))
    (hg := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) a) (legal_auto i J)) (Plot.app (hf J) a) (legal_auto 0 J))
    (f:=fun j => if j ∈ s then f j else 0)
    (g:=fun j => if j = i then f j else 0)
  rw [Hom.sum_ite_eq] at h
  rw [← h]
  refine Hom.sum_congr (fun j => ?_)
  by_cases e : j = i <;> simp [e,hi]

variable [C.Compact] [W.Graded] (a b)

set_option maxHeartbeats 4000000 in
/-- Sum bound with costs through any coarser scale. -/
theorem pole_sum_le {g : Scale} [g.Small I] (hg : g ≤ t.h)
    (f : I → (X ⟶ₕ Y)) (cost : I → G.R) {k : t.Speed}
    (h : ∀ i, a.pole b (f i) k ≤ₐ[g.v] cost i)
    (hf : Legal f) (hc : Legal cost) :
    a.pole b (∑ₕ i, f i) k ≤ₐ[g.v] Scale.sum cost := by
  classical
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  let F (s : IPred I) := ∑ₕ i, if i ∈ s then f i else 0
  have step (s) (i) (hi : i ∉ s) :
      a.pole b (F (plus i s)) k ≤ₐ[g.v] a.pole b (F s) k + cost i := by
    rw [show F (plus i s) = F s + f i from sum_plus (hf := by exact fun I => hf I) f hi]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _
     let q2 := Scale.R.val (pole a b (F s + f i) k)
     let q3 := Scale.R.val (pole a b (F s) k)
     let q4 := q3 + Scale.R.val (cost i)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := q2 - q4
     let q9 := max q8 0
     let q10 := Tropic.Step.zero q7
     let q11 := Tropic.Op.sub q7 q9 q10
     let q12 := max (q2 - (q3 + Scale.R.val (pole a b (f i) k))) 0
     let q13 := Tropic.Step.cost q7 (Scale.v g)
     let q14 := Tropic.Step.one q7
     let q15 := max (Scale.R.val (pole a b (f i) k) - Scale.R.val (cost i)) 0
     let q16 : (Tropic.Basis q7) := { base := 35, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v g) (Tropic.fork q7 3 (fun h => q12) fun h =>
                                        q9))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q11) fun h => q3) (Tropic.fork q7 7 (fun h => Scale.R.val (cost i)) (Tropic.fork q7 8 (fun h => q4) fun h => q8)))) (Tropic.fork q7 14
       (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q2) fun h => Tropic.Op.sub q7 q9 q8) (Tropic.fork q7 12 (fun h => q10) (Tropic.fork q7 13 (fun h => Scale.R.val (pole a b (f i) k) - Scale.R.val (cost i)) fun h => Scale.R.val (pole a b
       (f i) k)))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q15 (Scale.R.val (pole a b (f i) k) - Scale.R.val (cost i))) fun h => q15) (Tropic.fork q7 17 (fun h => q3 + Scale.R.val (pole a b (f i) k))
       (Tropic.fork q7 18 (fun h => q2 - (q3 + Scale.R.val (pole a b (f i) k))) fun h => Tropic.Op.sub q7 q12 (q2 - (q3 + Scale.R.val (pole a b (f i) k))))))) }
     have q17 := Tropic.spot_intro q7 q16 7 (Scale.R.val (cost i)) 35 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 6 q3 35 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q7 q16 8 q4 35 rfl rfl) (@Eq.refl (Hy ℝ) q4)
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 9 q8 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 q4 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 10 q2 35 rfl rfl) (Tropic.Op.subRow q7 q2 q4)
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (Tropic.Lin.rzNeg _ _ _ q19)
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 11 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q16 9 q8 35 rfl rfl) q9 _ (@Tropic.spot_intro q7 q16 4 q9 35 rfl rfl)
       (@Tropic.Op.subRow q7 q9 q8)) _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q11 _ (@Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) q10 _ (@Tropic.spot_intro q7 q16 12 q10 35 rfl rfl) q9 _
       (@Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 13 _ 35 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q7 q16 14 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.rzNeg q7 q16 _
       (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 13 _ 35 rfl rfl) q15 _ (@Tropic.spot_intro q7 q16 16 q15 35 rfl rfl) (@Tropic.Op.subRow q7 q15 _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 18 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 17 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q7 q16 10 q2 35 rfl rfl)
       (@Tropic.Op.subRow q7 q2 _)) _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 19 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 18 _ 35 rfl rfl) q12 _ (@Tropic.spot_intro q7 q16 3 q12 35 rfl rfl)
       (@Tropic.Op.subRow q7 q12 _)))
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 q3 _ (Tropic.spot_intro q7 q16 6 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 17 _ 35 rfl rfl) rfl) _ q23
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
     have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q10)
     have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q16 12 q10 35 rfl rfl) q26
     let q30 := Tropic.Step.two q7
     have q31 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q11 _ (@Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 12 q10 35 rfl rfl) q9 _
       (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
     have q32 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q16 12 q10 35 rfl rfl) rfl
     have q37 := @pole_add _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 (F s) (f i) k
     have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v t.h) q14 q12) (@Iff.refl _) q37
     have q49 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v g) q14 q15) (@Iff.refl _) (h i)
     have q57 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q16 15 _ 35 rfl rfl) (@Tropic.Op.maxX q7 _ q10)
     have q60 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q16 19 _ 35 rfl rfl) (@Tropic.Op.maxX q7 _ q10)
     have q70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl)
     have q71 := Tropic.Mag.ofUnit _ _ (Scale.v t.h) _ (Tropic.Mag.negUnit _ _ _ q70)
     have q72 := Tropic.spot_intro q7 q16 2 (Scale.v g) 35 rfl rfl
     have q76 := fun (q74 : Tropic.Good q7 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
     have q90 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))) 35 rfl rfl
     have q92 := fun (q1 : ¬AlmostLE (Scale.v g) q2 q4) => have q36 := (fun (q35 : ¬Tropic.Cmp q7 (Scale.v g) q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q39 := (Tropic.Step.cmp_link q7 (Scale.v g) q14 q9
       (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q41 := (fun (q29 : ¬Tropic.Cmp q7 q30 q9 q11) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) q29 :);
       have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q32 (Tropic.Pack.spot (Nat.pow 35 5)) q33 :); (Tropic.Lin.finish q7 q16 false q9 false (Tropic.Pack.spot (Nat.pow 35 4))
       (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 0 (@Tropic.checked q7 q16 _ 35 rfl rfl) q39 :) :); have q43 := (fun
       (q28 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 (Tropic.Op.maxComp q7 q8 q10 q28) :); have q44 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q7 q16 11 _ 35 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q27 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 11))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q25) _ q46 :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 :);
       have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q7
       (Scale.v g)) :); have q55 := (fun (q48 : Tropic.Promo q7 true q11 q15) => have q51 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q50 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q7 q16 _ _
       (@Tropic.Mag.weak q7 q16 _ q30 q9 _ (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q16 _ q30 q11 _
       (Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) q15 _ (Tropic.spot_intro q7 q16 16 q15 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) q50 (@Tropic.Mag.twoMark q7 _))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q16 16 q15 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) q49 q51 _ q53 (@Tropic.checked q7 q16 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q7 q16 16 q15 35 rfl rfl) q55 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q56 (Tropic.Pack.spot (Nat.pow 35 15)) q57 :); have q66 := (fun
       (q63 : Tropic.Good q7 true true q11) => have q64 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7 q8 q10) q63 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q64 :) :); have q68 := (fun
       (q5 : ¬Tropic.Promo q7 true q11 q12) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q16 3 q12 35 rfl rfl) q5 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q59
       (Tropic.Pack.spot (Nat.pow 35 19)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q47 _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) :); (Tropic.Lin.finish q7 q16 true q11 true (Tropic.Pack.spot (Nat.pow 35 5))
       (@Tropic.spot_intro q7 _ 5 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6))
       (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 14)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.spot (Nat.pow 35 15)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.spot (Nat.pow 35 19))))) q62 0 (@Tropic.checked q7 q16 _ 35 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q68) :); have q82 := (fun (q73 : Tropic.Cmp q7 q30 q13 q14) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q13 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) q73 q76
       (Tropic.Mag.twoMark q7 (Scale.v t.h)) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q13 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q71 _ q77) (@Tropic.checked q7 q16 _ 35 rfl rfl) :);
       have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q38) q78 :);
       have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.weak q7 q16 _ q30 q9 _ (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 5 q11 35 rfl rfl)
       (Classical.byContradiction q41) q39 (Tropic.Mag.twoMark q7 (Scale.v t.h))) _ (@Tropic.Mag.weak q7 q16 _ q30 q11 _ (Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) q12 _ (Tropic.spot_intro q7 q16 3 q12 35 rfl rfl) q69 q50
       (Tropic.Mag.twoMark q7 (Scale.v t.h)))) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 3 q12 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) q38 (Tropic.Step.cmp_link _ q30 _ _ q69 q50) _ q80
       (@Tropic.checked q7 q16 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q16 0 q13 35 rfl rfl) _ _ q72 (Tropic.Step.cost_ub _ _ q82) q76 (Tropic.Mag.twoMark q7
       (Scale.v t.h)) :); have q84 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.cost_ub _ _ q82) q76 :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) hg q84 (Tropic.Mag.rootMark q7
       (Scale.v t.h)) :); have q86 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q83 _ q85) :); have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q13 35 rfl rfl) _ q86
       (@Tropic.checked q7 q16 _ 35 rfl rfl) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) (Classical.byContradiction q36)
       (Tropic.Step.cmp_z _ _ _ _ q38) q87 :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.weak q7 q16 _ q30 q9 _ (Tropic.spot_intro q7 q16 4 q9 35 rfl rfl) q11 _
       (Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) (Classical.byContradiction q41) q39 (Tropic.Mag.twoMark q7 (Scale.v t.h))) _ (@Tropic.Mag.weak q7 q16 _ q30 q11 _ (Tropic.spot_intro q7 q16 5 q11 35 rfl rfl) q12 _
       (Tropic.spot_intro q7 q16 3 q12 35 rfl rfl) q69 q50 (Tropic.Mag.twoMark q7 (Scale.v t.h)))) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 3 q12 35 rfl rfl) _ _
       (Tropic.spot_intro q7 q16 1 q14 35 rfl rfl) q38 (Tropic.Step.cmp_link _ q30 _ _ q69 q50) _ q89 q90 :); (Tropic.Mag.finish _ _ q91 :)
     exact Classical.byContradiction q92)
  have t₁ := ipred_le_sum_thru (hμ := by 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2 _ _ qi3
                                       exact fun (q1 : Probe) => have q30 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (IPred I)) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _
                                         (@Obj.instAllLegal G κC C) X q2 :); have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G κC C) Y q2 :); have q8 := (Plot.app (Plot.app (@legal_pole _ _ _ κH H t W qi2 q2) q6) q7 :);
                                         have q9 := (@legal_auto _ _ _ (@allLegal G κC C κH H t W X X') a q2 :); have q10 := (Plot.app (Plot.app (Plot.app q8 (qi3 q2)) (this q2)) q9 :); have q11 := (@legal_auto _ _ _
                                         (@allLegal G κC C κH H t W Y Y') b q2 :); have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q2 :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q2.obj) => qi1) :);
                                         have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Hom.legal_sum G κC C q2) q12) (fun (q13 : NSA.Obj.El q2.obj) => qi1) q14 :); have q26 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q2.obj))
                                         (q18 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q16 :); have q21 := (@legal_auto _ _ _
                                         (NSA.instAllLegalEl (GermKit.U.standard Type)) (fixed Prop) q16 :); have q22 := (Plot.app (@legal_ieval_const q16.obj q2.obj q17 q16) (plot_id q16) :); have q23 := (Plot.app (Plot.app (Plot.app
                                         (legal_ieval q16) q20) q21) (Plot.app (Plot.asLegal q5 q16) q22) :); have q24 := (@legal_auto _ _ _ (@Hom.instAllLegal G κC C X Y) 0 q16 :); (plot_ite (Plot.app (legal_truth q16) (Plot.app q23 q19))
                                         (Plot.app (hf q16) q19) q24 :) :); have q27 := (@plot_fun q2 (fun i => NSA.Obj.El I) (fun i x => Hom X Y) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                         Hom.instLawZoneSpace) (fun i i_1 => if i_1 ∈ q4 i then f i_1 else 0) q26 :); have q28 := (Plot.app (Plot.app q10 q11) (Plot.app (Plot.app (Plot.app q15 q6) q7) q27) :); have q29 := (@legal_auto _ _ _
                                         (@Roof.Speed.instAllLegal G t) k q2 :); (Plot.app q28 q29 :) :); (@plot_fun q1 (fun i => NSA.Obj.El (IPred I)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i =>
                                                                                                             instLawElInternalSpaceDyn (IPred I)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i s => pole a b
                                                                                                             (F s) k) q30 :))) (hf := by 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       exact fun (q1 : Probe) => hc q1)) (hg.trans t.gaps.2.2.le)
    (fun s => a.pole b (F s) k) cost step
  simp [F] at t₁
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _ _
   let q2 := Scale.R.val (pole a b (Hom.sum fun i => f i) k)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q2 - Scale.R.val (Scale.sum cost)
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q5
   let q9 := Tropic.Op.sub q5 q7 q8
   let q10 := Scale.R.val (pole a b 0 k) - 0
   let q11 := Tropic.Step.cost q5 (Scale.v g)
   let q12 := Tropic.Step.one q5
   let q13 := Tropic.Op.sub q5 q7 q6
   let q14 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q12) (Tropic.fork q5 2 (fun h => Scale.v g) fun h => q10)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => q7) fun h => q9) (Tropic.fork q5 6 (fun h => q6) fun h => Scale.R.val (Scale.sum cost)))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => q2) fun h => q13)
     (Tropic.fork q5 10 (fun h => q8) fun h => Scale.R.val (pole a b 0 k))) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Scale.R.val (pole a b 0 k) + Scale.R.val (Scale.sum cost)) fun h => q2 - (Scale.R.val (pole a b 0 k) + Scale.R.val
     (Scale.sum cost))) (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 (max (q2 - (Scale.R.val (pole a b 0 k) + Scale.R.val (Scale.sum cost))) 0) (q2 - (Scale.R.val (pole a b 0 k) + Scale.R.val (Scale.sum cost)))) fun h => max
     (q2 - (Scale.R.val (pole a b 0 k) + Scale.R.val (Scale.sum cost))) 0))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 9 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 10 q8 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
   have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 6 q6 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 8 q2 27 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q17
   have q19 := Tropic.spot_intro q5 q14 11 (Scale.R.val (pole a b 0 k)) 27 rfl rfl
   have q20 := Tropic.Op.subRow q5 (Scale.R.val (pole a b 0 k)) q8
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 10 q8 27 rfl rfl) _ _ q19 q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 14 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 15 _ 27 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 7 _ 27 rfl rfl) _ _
     (@Tropic.spot_intro q5 q14 12 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 12 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 q14 8 q2 27 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q23)
   let q27 := Tropic.Step.two q5
   have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) q12 q10) (@Iff.refl _) (@pole_zero _ _ _ _ _ _ _ X Y X' Y' a b qi2 qi3 k)
   have q32 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q14 10 q8 27 rfl rfl) rfl
   have q36 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))) 27 rfl rfl
   have q51 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q14 14 _ 27 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
   have q62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl)
   have q63 := Tropic.Mag.ofUnit _ _ (Scale.v t.h) _ (Tropic.Mag.negUnit _ _ _ q62)
   have q64 := Tropic.spot_intro q5 q14 2 (Scale.v g) 27 rfl rfl
   have q68 := fun (q66 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q66)
   have q82 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) 27 rfl rfl
   have q84 := fun (q1 : ¬AlmostLE (Scale.v g) q2 (Scale.R.val (Scale.sum cost))) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 (Scale.v g) q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q38 := (fun (q26 : ¬Tropic.Cmp q5 q27 q7 q9) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) q26 :);
     have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) q32 (Tropic.Pack.spot (Nat.pow 27 5)) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q34 :);
     (Tropic.Lin.finish q5 q14 false q7 false (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
     (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 5)))) q35 0 q36 q31 :) :); have q40 := (fun
     (q25 : ¬Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 (Tropic.Op.maxComp q5 q6 q8 q25) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :);
     have q42 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q14 9 q13 27 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q42 :);
     have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q5
     (Scale.v g)) :); have q48 := (fun (q44 : Tropic.Promo q5 true q9 (max (q2 - (Scale.R.val (pole a b 0 k) + Scale.R.val (Scale.sum cost))) 0)) => have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q14 _ _
     (@Tropic.Mag.weak q5 q14 _ q27 q7 _ (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) (Classical.byContradiction q38) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q27 q9 _
     (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 15 _ 27 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q44) (@Tropic.Step.cmp_link q5 q27 q7 q9 (Classical.byContradiction q38) q31) (@Tropic.Mag.twoMark q5 _))) :);
     have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 15 _ 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t₁) (@Tropic.Step.cmp_link q5 q27 q9 _
     (@Tropic.Step.promo_cmp q5 q9 _ _ q44) (@Tropic.Step.cmp_link q5 q27 q7 q9 (Classical.byContradiction q38) q31)) _ q46 (@Tropic.checked q5 q14 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
     have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 15 _ 27 rfl rfl) q48 :); have q57 := (fun (q54 : Tropic.Good q5 true true q9) => have q55 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q54 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 q55 :) :); have q59 := (fun (q3 : ¬Tropic.Promo q5 true q9 q10) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q10 27 rfl rfl) q3 :);
     have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q50 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 15))) q49 _ q52 :); (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro q5 _ 5 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot
     (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q53) 0 (@Tropic.checked q5 q14 _ 27 rfl rfl) q57 :) :);
     have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 :); have q74 := (fun (q65 : Tropic.Cmp q5 q27 q11 q12) =>
     have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) q65 q68 (Tropic.Mag.twoMark q5 (Scale.v t.h)) :); have q70 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q63 _ q69) (@Tropic.checked q5 q14 _ 27 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) q70 :); have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q27 q7 _
     (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) (Classical.byContradiction q38) q31 (Tropic.Mag.twoMark q5 (Scale.v t.h))) _ (@Tropic.Mag.weak q5 q14 _ q27 q9 _
     (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 3 q10 27 rfl rfl) q60 q61 (Tropic.Mag.twoMark q5 (Scale.v t.h)))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q14 3 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) q30 (Tropic.Step.cmp_link _ q27 _ _ q60 q61) _ q72 (@Tropic.checked q5 q14 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :);
     have q75 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ _ q64 (Tropic.Step.cost_ub _ _ q74) q68 (Tropic.Mag.twoMark q5 (Scale.v t.h)) :); have q76 := (Tropic.Step.cmp_link _ q27 _ _
     (Tropic.Step.cost_ub _ _ q74) q68 :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) hg q76 (Tropic.Mag.rootMark q5 (Scale.v t.h)) :); have q78 := (Tropic.Mag.plus _ _ _ _ q63 _
     (Tropic.Mag.plus _ _ _ _ q75 _ q77) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 27 rfl rfl) _ q78 (@Tropic.checked q5 q14 _ 27 rfl rfl) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.plus q5 q14 _ _
     (@Tropic.Mag.weak q5 q14 _ q27 q7 _ (Tropic.spot_intro q5 q14 4 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) (Classical.byContradiction q38) q31 (Tropic.Mag.twoMark q5 (Scale.v t.h))) _
     (@Tropic.Mag.weak q5 q14 _ q27 q9 _ (Tropic.spot_intro q5 q14 5 q9 27 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 3 q10 27 rfl rfl) q60 q61 (Tropic.Mag.twoMark q5 (Scale.v t.h)))) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q14 3 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 27 rfl rfl) q30 (Tropic.Step.cmp_link _ q27 _ _ q60 q61) _ q81 q82 :); (Tropic.Mag.finish _ _ q83 :)
   exact Classical.byContradiction q84)

theorem pole_sum [t.h.Small I] (f : I → (X ⟶ₕ Y)) (k : t.Speed := t.fast)
    (hf : Legal f) :
    a.pole b (∑ₕ i, f i) k ≤ₐ[t.h.v] Scale.sum (fun i => a.pole b (f i) k) := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  exact a.pole_sum_le (hf := by exact fun I => hf I)
    (hc := by rename_i p4_1 p4_2 p4_3 p4_4; exact fun I_1 => plot_fun fun J r x a_1 => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pole J) (legal_auto X J) :) (legal_auto Y J) :) (p4_4 J) :)
                                                                                          (this J) :) (legal_auto a J) :) (legal_auto b J) :) (Plot.app (hf J) a_1 :) :) (legal_auto k J) :)) b le_rfl f _ (
                                    fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1
                                                 let q2 := Scale.R.val (pole a b (f qi1) k)
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := q2 - q2
                                                 let q6 := max q5 0
                                                 let q7 := Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)
                                                 let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Op.sub q4 q6 q5)) (Tropic.fork q4 3
                                                   (fun h => q6) (Tropic.fork q4 4 (fun h => q7) fun h => Tropic.Step.zero q4)) }
                                                 have q9 := Tropic.spot_intro q4 q8 2 (Tropic.Op.sub q4 q6 q5) 13 rfl rfl
                                                 have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q6 13 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                                                 have q11 := Tropic.spot_intro q4 q8 5 (Tropic.Step.zero q4) 13 rfl rfl
                                                 have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 4 q7 13 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q4 q8 3 q6 13 rfl rfl) (Tropic.Op.subRow q4 q6 (Tropic.Step.zero q4))
                                                 have q13 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q2 13 rfl rfl)
                                                   (Tropic.Op.subRow q4 q2 q2)
                                                 have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                                                 have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
                                                 let q20 := Tropic.Step.one q4
                                                 have q24 := fun (q22 : Tropic.Good q4 false false q20) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
                                                 have q29 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 13 3)) 1))) 13 rfl rfl
                                                 have q43 := fun (q1 : ¬AlmostLE (Scale.v t.h) q2 q2) => have q21 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v t.h) q20 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :);
                                                   have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q31 := (fun (q18 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q7) =>
                                                   have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q8 4 q7 13 rfl rfl) q18 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5))
                                                   (Tropic.Lin.ofGood _ _ false q6 false _ _ q11 rfl) (Tropic.Pack.spot (Nat.pow 13 4)) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q6 _
                                                   (Tropic.Lin.rzNeg _ _ _ q12)) _ q27 :); (Tropic.Lin.finish q4 q8 false q6 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q8 3 q6 13 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))) q28 0 q29 q25 :) :); have q34 := (fun (q17 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) =>
                                                   have q32 := (Tropic.Op.maxComp q4 q5 (Tropic.Step.zero q4) q17 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q25 q32 :) :); have q35 := (Tropic.Step.of_zero _ _ true
                                                   (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q16) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 13 2))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) _ q36 :); have q41 := (fun
                                                   (q38 : Tropic.Good q4 true true q7) => have q39 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q5 (Tropic.Step.zero q4)) q38 :); (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q31) q25 q39 :) :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                                                     (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 13 2))))) q37 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q41 :)
                                                 exact Classical.byContradiction q43))

variable [W.HasPi] [t.r.Small I] (α)

theorem pole_coords (f : X ⟶ₕ Πₕ i, A i) (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    a.pole (pi α hA hA' hα) f k ≤ₐ[t.h.v]
      Scale.sum (fun i => a.pole (α i) ((Hom.eval A i).comp f) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have : Legal X' := a.legal_hot
  have h := a.pole_sum_le (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto X J)) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto (Obj.pi fun i => A i) J))
                                      (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (Plot.app (Plot.app
                                      (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i =>
                                      ‹Scale.Small G I›)) (hA J)) a))) (legal_auto f J)) (hc := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pole J)
                                                                                                     (legal_auto X J)) (Plot.app (hA J) a_1)) (this J)) (Plot.app (hA' J) a_1)) (legal_auto a J)) (Plot.app (hα J) a_1)) (Plot.app (Plot.app
                                                                                                     (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto X J)) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a_1)) (Plot.app
                                                                                                     (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a_1))
                                                                                                     (legal_auto f J))) (legal_auto k J)) (pi (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I)
    (hα := by exact fun I => hα I) α) le_rfl
    (fun i => ((Hom.single A i).comp (Hom.eval A i)).comp f)
    (fun i => a.pole (α i) ((Hom.eval A i).comp f) k) (k:=k)
    (fun i => by rw [Hom.comp_assoc]; exact a.pole_before_arrow (arrow_single (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i) _ k)
  rw [← Hom.sum_comp (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i => A i) J))
                                 (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J)
    (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) f, Hom.sum_single_eval (hA := by exact fun I => hA I) A, Hom.id_comp] at h
  exact h

theorem pole_cocoords (f : (Πₕ i, A i) ⟶ₕ X) (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    (pi α hA hA' hα).pole a f k ≤ₐ[t.h.v]
      Scale.sum (fun i => (α i).pole a (f.comp (Hom.single A i)) k) := by
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have : Legal X' := a.legal_hot
  have h := (pi (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α).pole_sum_le
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto X J)) (legal_auto f J))
                (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (Plot.app (Plot.app (Plot.app
    (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)))
    (hc := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pole J) (Plot.app (hA J) a_1)) (legal_auto X J)) (Plot.app (hA' J) a_1)) (this J)) (Plot.app
                (hα J) a_1)) (legal_auto a J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (Plot.app (hA J) a_1)) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto X J)) (legal_auto f J)) (Plot.app (Plot.app
                (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a_1))) (legal_auto k J)) a le_rfl
    (fun i => f.comp ((Hom.single A i).comp (Hom.eval A i)))
    (fun i => (α i).pole a (f.comp (Hom.single A i)) k) (k:=k)
    (fun i => by rw [← Hom.comp_assoc]; exact a.pole_after_arrow (arrow_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i) _ k)
  rw [← Hom.comp_sum (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (legal_auto (Obj.pi fun i => A i) J))
                                 (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J)
    (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a)) f, Hom.sum_single_eval (hA := by exact fun I => hA I) A, Hom.comp_id] at h
  exact h

theorem pole_pi (f : ∀ i, X ⟶ₕ A i) (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) (hf : Legal f) :
    a.pole (pi α hA hA' hα) (Hom.pi f) k ≤ₐ[t.h.v]
      Scale.sum (fun i => a.pole (α i) (f i) k) := by
  exact Eq.mp
          (congrArg
            (AlmostLE (Scale.v t.h)
              ↑(pole a (pi α (fun I => hA I) (fun I => hA' I) fun I => hα I) (Hom.pi f) k))
            (congrArg Scale.R.val
              (Scale.sum.congr_simp (fun i => pole a (α i) (Hom.comp (Hom.eval A i) (Hom.pi f)) k)
                (fun i => pole a (α i) (f i) k)
                (funext fun i =>
                  congrFun'
                    (congrArg (@pole G κC C κH H t W X (A i) X' (A' i) a (α i))
                      (Hom.eval_comp_pi (id fun I => hA I) (id fun I => hf I)))
                    k))))
          (pole_coords a α (Hom.pi f) k (fun I => hA I) (fun I => hA' I) fun I => hα I)

theorem pole_copi (f : ∀ i, A i ⟶ₕ X) (k : t.Speed := t.fast)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) (hf : Legal f) :
    (pi α hA hA' hα).pole a (Hom.copi f) k ≤ₐ[t.h.v]
      Scale.sum (fun i => (α i).pole a (f i) k) := by
  exact Eq.mp
          (congrArg
            (AlmostLE (Scale.v t.h)
              ↑(pole (pi α (fun I => hA I) (fun I => hA' I) fun I => hα I) a (Hom.copi f) k))
            (congrArg Scale.R.val
              (Scale.sum.congr_simp (fun i => pole (α i) a (Hom.comp (Hom.copi f) (Hom.single A i)) k)
                (fun i => pole (α i) a (f i) k)
                (funext fun i =>
                  congrFun'
                    (congrArg (@pole G κC C κH H t W (A i) X (A' i) X' (α i) a)
                      (Hom.copi_comp_single (id fun I => hA I) (id fun I => hf I)))
                    k))))
          (pole_cocoords a α (Hom.copi f) k (fun I => hA I) (fun I => hA' I) fun I => hα I)

variable (I)

set_option maxHeartbeats 4000000 in
theorem pole_diag (k : t.Speed := t.fast) :
    a.pole (a.copow I) (Hom.diag I X) k =ₐ[t.h.v] 0 := by
  have : Legal X' := a.legal_hot
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have hd : Hom.diag I X = Hom.pi (fun _ : I => Hom.id X) := by ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact of_eq_true (Eq.trans (congr (congrArg Eq (Hom.eval_diag p4_6 p4_7)) (Eq.trans (Hom.eval_pi (id fun I_1 => plot_fun
    fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto (Hom.id X) J)) (Hom.id_apply p4_6))) (eq_self p4_6)))
  rw [hd]
  unfold copow
  have h := a.pole_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hA' := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => p4_5 J)
    (hα := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (hf := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Hom.id X) J) (fun _ : I => a) (fun _ => Hom.id X) k
  rw [Scale.sum_const (I:=I) (a.pole a (Hom.id X) k)] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6
   let q2 := Scale.v t.h
   have q3 := @legal_hot G κC C κH H t W X X' a
   have q4 := @copow._proof_1 G κC C X I
   have q5 := @copow._proof_2 G κH H X' I
   have q6 := @copow._proof_3 G κC C κH H t W X X' I a
   let q7 := Scale.R.val (pole a (have this := q3; pi (fun x => a) q4 (q5 this) q6) (Hom.pi fun x => Hom.id X) k)
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := 0 - q7
   let q12 := max q11 0
   let q13 := Tropic.Op.sub q10 q12 q11
   have q22 := fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q14.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q18 : Plot q17) => @legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q15 :);
     (@plot_fun q14 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κC C) (@zoneSpace G κC C))) (fun i => instLawElInternalSpaceDyn I)
        (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X) q20 :)
   have q30 := fun (q23 : Probe) => have q28 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q23.obj)) (q26 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q27 : Plot q26) => qi6 q24 :);
     (@plot_fun q23 (fun i => NSA.Obj.El I) (fun i x => HPrime → HX.Obj H) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H)
        (@zoneSpace G κH H)))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i x => X') q28 :)
   have q39 := fun (q31 : Probe) => have q37 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q31.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q35 : Plot q34) => @legal_auto _ _ _ (@allLegal G κC C κH H t W X X') a q32 :);
     (@plot_fun q31 (fun i => NSA.Obj.El I) (fun i x => W.Bundle X X') (internalSpace Dyn) W.space (fun i => instLawElInternalSpaceDyn I) (fun i x => W.law X X') (fun i x => a) q37 :)
   let q40 : (Hy ℝ) := hnatCast (hcard I)
   let q41 := Scale.R.val (pole a (pi (fun x => a) q22 q30 q39) (Hom.pi fun x => Hom.id X) k) - Scale.R.val (Scale.res G q40 * pole a a (Hom.id X) k)
   let q42 := max q41 0
   let q43 := Tropic.Step.one q10
   let q44 := q7 - 0
   let q45 := Scale.R.val (Scale.res G q40)
   let q46 := Scale.R.val (pole a a (Hom.id X) k)
   let q47 := q45 * q46
   let q48 := Tropic.Step.zero q10
   let q49 := Tropic.Op.sub q10 q12 q48
   let q50 := q40 - q45
   let q51 : (Tropic.Basis q10) := { base := 21, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q42) fun h => q43) (Tropic.fork q10 2 (fun h => q44) fun h => q7)) (Tropic.fork q10 5
                                       (Tropic.fork q10 4 (fun h => q13) fun h => q41) (Tropic.fork q10 6 (fun h => q47) (Tropic.fork q10 7 (fun h => Tropic.Op.sub q10 q42 q41) fun h => q11)))) (Tropic.fork q10 13 (Tropic.fork q10 10
     (Tropic.fork q10 9 (fun h => q48) fun h => q12) (Tropic.fork q10 11 (fun h => q49) (Tropic.fork q10 12 (fun h => q46 - 0) fun h => q46))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => q45) fun h => q40) (Tropic.fork q10 16
     (fun h => q50) (Tropic.fork q10 17 (fun h => Scale.v G) fun h => Tropic.Step.cost q10 (Scale.v G))))) }
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q51 5 q41 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Tropic.Op.subRow q10 q7 q47)
   have q53 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q51 _ _ (@Tropic.spot_intro q10 q51 7 _ 21 rfl rfl) q41 _ (Tropic.spot_intro q10 q51 5 q41 21 rfl rfl) q42 _ (@Tropic.spot_intro q10 q51 0 q42 21 rfl rfl)
     (@Tropic.Op.subRow q10 q42 q41))
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q51 8 q11 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) (Tropic.Op.subRow q10 q48 q7)
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q51 11 q49 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) (Tropic.Op.subRow q10 q12 q48)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 q13 _ (@Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q11 _ (Tropic.spot_intro q10 q51 8 q11 21 rfl rfl) q12 _
     (@Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) (@Tropic.Op.subRow q10 q12 q11))) _ q55
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q53) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q56)
   let q60 := Tropic.Mag.join q10 (Scale.v G) q2
   have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q60)
   have q63 := @pole_nonneg _ _ _ _ _ _ _ X X X' X' a a qi2 qi3 (Hom.id X) k
   have q64 := @Iff.mp _ (¬Tropic.Cmp q10 q2 q43 (max (0 - q46) 0)) (@Iff.refl _) q63
   have q65 := Tropic.checked q10 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 15))))) 21 rfl rfl
   have q67 := Tropic.spot_intro q10 q51 17 (Scale.v G) 21 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q10 q2 (Scale.v G) q43) (Iff.refl (¬Grow q2 (Scale.v G) 1)) (@And.right _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl)
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q69) _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.marked q10 q51 q60 _ _ (@Tropic.spot_intro q10 q51 18 _ 21 rfl rfl) (@Tropic.Mag.leftMark q10 q60 _ q2
     (Tropic.Mag.rootMark q10 q60))) _ (@Tropic.Mag.weak q10 q51 q60 _ _ _ q67 _ _ (@Tropic.spot_intro q10 q51 18 _ 21 rfl rfl) (@Tropic.Step.cost_lb q10 _) (@Tropic.Step.cmp_z q10 q2 _ q43 q68) (@Tropic.Mag.twoMark q10 q60)))
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) _ _ q67 q68 (Tropic.Step.cmp_z _ _ _ _ q64) _ q70 (@Tropic.checked q10 q51 _ 21 rfl rfl)
   have q73 := fun (q59 : ¬Tropic.Cmp q10 (Scale.v G) q40 q43) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Scale.small_mod _ _ this)
     (Tropic.Step.cmp_z _ _ _ _ q59) q61 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) q59 (Tropic.Step.cmp_z _ _ _ _ q64) _ q62 q65 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) :)
   have q74 := Tropic.Op.impApp _ _ (@Scale.res_approx G q40) (Classical.byContradiction q73)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q43 q50) (@Iff.refl _) q74
   let q77 := Tropic.Step.two q10
   have q78 := Tropic.Lin.ofZero _ _ false q45 _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 q50 _ (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) q45 _ (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q40 _
     (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) (@Tropic.Op.subRow q10 q40 q45)))
   have q81 := Tropic.Lin.ofZero _ _ false q46 _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) q48 _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) q46 _
     (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) (@Tropic.Op.subRow q10 q46 q48)))
   have q82 := Tropic.Lin.ofGood _ _ false q46 false _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) rfl
   have q87 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 q13 _ (@Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q11 _ (Tropic.spot_intro q10 q51 8 q11 21 rfl rfl) q12 _
     (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) (@Tropic.Op.subRow q10 q12 q11)))
   have q88 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) rfl
   have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q87) (Tropic.Pack.spot (Nat.pow 21 9)) q88
   have q92 := Tropic.Lin.ofGood _ _ false q44 true _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) rfl
   have q145 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q10 q51 7 _ 21 rfl rfl) (Tropic.Op.maxX q10 q41 q48)
   have q156 := @Iff.mp _ (¬Tropic.Cmp q10 q2 q43 q42) (@Iff.refl _) h
   have q157 := Tropic.checked q10 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) 21 rfl rfl
   have q159 := fun (q1 : ¬AlmostEq q2 q7 0) => have q97 := (fun (q96 : ¬Tropic.Cmp q10 q2 q43 q44) => q1 (@Iff.mpr _ _ (@Iff.refl _) q96) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97)
     (Tropic.Step.cmp_z _ _ _ _ q64) :); have q100 := (fun (q91 : ¬Tropic.Cmp q10 q77 q44 q7) => have q93 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q91 :); have q94 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q92 (Tropic.Pack.spot (Nat.pow 21 3)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q51 _ q44 _ (@Tropic.Lin.radd q10 q51 q44 _
     (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q48 _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (@Tropic.Op.subRow q10 q7 q48))) _ q94 :); (Tropic.Lin.finish q10 q51 false q44 false
     (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.spot (Nat.pow 21 3)))) q95 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q98 :) :);
     have q101 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) q98 :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl)
     (Classical.byContradiction q97) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.rootMark q10 q2) :); have q105 := (fun (q90 : Tropic.Cmp q10 q77 q7 q12) => have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q10 q51 q2 _
     (@Tropic.Mag.weak q10 q51 q2 q77 q44 _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98 (@Tropic.Mag.twoMark q10 q2)) _
     (@Tropic.Mag.weak q10 q51 q2 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q12 _ (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) q90 q101 (@Tropic.Mag.twoMark q10 q2))) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_nonneg G κC C κH H t W X _ X' _ a _ qi2 qi3 _ k)) (Tropic.Step.cmp_link _ _ _ _ q90 q101) _ q103
     (@Tropic.checked q10 q51 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) q105 :); have q110 := (fun
     (q86 : ¬Tropic.Cmp q10 q77 q7 q13) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q86 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10))) q106 (Tropic.Pack.spot (Nat.pow 21 4)) q107 :); (Tropic.Lin.finish q10 q51 false q7 false (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))
     (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q108) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q101 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q101 :); have q139 := (fun
     (q58 : Tropic.Promo q10 true q13 q47) => have q113 := (fun (q85 : Tropic.Good q10 false false q46) => Tropic.Step.cmp_link _ q77 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (Tropic.Step.prod_right q10 q45 q46 q47 rfl q85) :);
     have q115 := (fun (q80 : ¬Tropic.Cmp q10 q77 q46 (q46 - 0)) => have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) q80 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 21 9)) q82 (Tropic.Pack.spot (Nat.pow 21 12)) q83 :); (Tropic.Lin.finish q10 q51 false q46 false (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot
     (Nat.pow 21 12)))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q84) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q113 :) :); have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q113 :); have q119 := (fun
     (q117 : Tropic.Good q10 false false q45) => Tropic.Step.cmp_link _ q77 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (Tropic.Step.prod_left q10 q45 q46 q47 rfl q117) :); have q123 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q10 q51 q2 q77 q46 _ (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) (Classical.byContradiction q115) q113 (@Tropic.Mag.twoMark q10 q2)) _ (@Tropic.Mag.plus q10 q51 q2 _
     (@Tropic.Mag.weak q10 q51 q2 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) (Classical.byContradiction q110) q101 (@Tropic.Mag.twoMark q10 q2)) _
     (@Tropic.Mag.weak q10 q51 q2 q77 q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q47 _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (@Tropic.Mag.twoMark q10 q2))) :); have q126 := (fun
     (q79 : Tropic.Cmp q10 q77 q45 q40) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Scale.small_mod _ _ this)
     (Tropic.Step.cmp_link _ _ _ _ q79 q119) (Tropic.Mag.rootMark q10 q2) :); have q121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q51 q2 _ (@Tropic.Mag.ofMul q10 q51 q45 _ (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q46 _
     (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) q47 _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q77 q13 q47 (Tropic.Step.promo_cmp _ _ _ _ q58) q111))) _ q120 :); have q122 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q10 q51 q2 _ (@Tropic.Mag.ofUnit q10 q51 q2 _ (@Tropic.Mag.negUnit q10 q51 _ q69)) _ q102) _ q121 :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q51 q2 _ (@Tropic.Mag.weak q10 q51 q2 q77 q44 _
     (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98 (@Tropic.Mag.twoMark q10 q2)) _ (@Tropic.Mag.weak q10 q51 q2 q77 q45 _
     (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q40 _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) q79 q119 (@Tropic.Mag.twoMark q10 q2))) _ q123 :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_id G κC C κH H t W X X' a qi2 qi3 k)) q116 _ (Tropic.Mag.plus _ _ _ _ q122 _ q124)
     (@Tropic.checked q10 q51 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q125 :) :); have q127 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) q126 :); have q131 := (fun
     (q76 : ¬Tropic.Cmp q10 q77 q45 q50) => have q128 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) q76 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 15))) q127 (Tropic.Pack.spot (Nat.pow 21 16)) q128 :); (Tropic.Lin.finish q10 q51 false q45 true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
     (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q129) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q119 :) :); have q132 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q131) q119 :);
     have q133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q51 q60 _ (@Tropic.Mag.ofMul q10 q51 q45 _ (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q46 _ (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) q47 _
     (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q77 q13 q47 (Tropic.Step.promo_cmp _ _ _ _ q58) q111))) _ (@Tropic.Mag.strong q10 q51 q60 q2 _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) q43 _
     (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_id G κC C κH H t W X X' a qi2 qi3 k)) q116) :); have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.ofUnit q10 q51 q60 _
     (@Tropic.Mag.negUnit q10 q51 _ q69)) _ (@Tropic.Mag.weak q10 q51 q60 q2 q43 _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) q44 _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) (Classical.byContradiction q97)
     (Tropic.Step.cmp_z _ _ _ _ q64) q61)) _ q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q51 q60 q77 q46 _ (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl)
     (Classical.byContradiction q115) q113 (@Tropic.Mag.twoMark q10 q60)) _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.weak q10 q51 q60 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q13 _
     (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) (Classical.byContradiction q110) q101 (@Tropic.Mag.twoMark q10 q60)) _ (@Tropic.Mag.weak q10 q51 q60 q77 q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q47 _
     (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (@Tropic.Mag.twoMark q10 q60))) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.weak q10 q51 q60 q77 q44 _
     (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98 (@Tropic.Mag.twoMark q10 q60)) _ (@Tropic.Mag.weak q10 q51 q60 q77 q45 _
     (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q50 _ (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) (Classical.byContradiction q131) q119 (@Tropic.Mag.twoMark q10 q60))) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) q75 q132 _ (Tropic.Mag.plus _ _ _ _ q134 _ q136) (@Tropic.checked q10 q51 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q137 q71) :) :); have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q57)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q140 :); have q143 := (Tropic.Step.of_zero _ q49 true (Tropic.Op.maxComp q10 q11 q48 q111) :); have q144 := (Tropic.Lin.ofGood q10 q51 true q13 true q49 (Tropic.Pack.spot
     (Nat.pow 21 11)) (Tropic.spot_intro q10 q51 11 q49 21 rfl rfl) q143 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q144 :); have q151 := (fun
     (q148 : Tropic.Good q10 true true q13) => have q149 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q10 q11 q48) q148 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q101 q149 :) :); have q153 := (fun
     (q8 : ¬Tropic.Promo q10 true q13 q42) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q51 0 q42 21 rfl rfl) q8 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0))) q142 _ q146 :); (Tropic.Lin.finish q10 q51 true q13 true (Tropic.Pack.spot (Nat.pow 21 4)) (@Tropic.spot_intro q10 _ 4 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))))
     (Tropic.Lin.plus _ _ _ _ _ q141 _ q147) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q151 :) :); have q154 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q153) :); have q155 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q10 q51 q2 _ q102 _ (@Tropic.Mag.weak q10 q51 q2 q77 q44 _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98
     (@Tropic.Mag.twoMark q10 q2))) _ (@Tropic.Mag.plus q10 q51 q2 _ (@Tropic.Mag.weak q10 q51 q2 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) (Classical.byContradiction q110) q101
     (@Tropic.Mag.twoMark q10 q2)) _ (@Tropic.Mag.weak q10 q51 q2 q77 q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q42 _ (Tropic.spot_intro q10 q51 0 q42 21 rfl rfl) q154 q111 (@Tropic.Mag.twoMark q10 q2))) :);
     have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 0 q42 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) q156 (Tropic.Step.cmp_link _ q77 _ _ q154 q111) _ q155 q157 :); (Tropic.Mag.finish _ _ q158 :)
   exact Classical.byContradiction q159)

set_option maxHeartbeats 4000000 in
theorem pole_codiag (k : t.Speed := t.fast) :
    (a.copow I).pole a (Hom.codiag I X) k =ₐ[t.h.v] 0 := by
  have : Legal X' := a.legal_hot
  have : t.h.Small I := Scale.Small.mono (inferInstance : t.r.Small I) t.gaps.2.1.le
  have hd : Hom.codiag I X = Hom.copi (fun _ : I => Hom.id X) := by
    refine Hom.pi_left_ext (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (fun _ => ?_)
    ext; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.codiag I X) (Hom.single (fun i => X) p4_6) p4_7) (Hom.codiag_single p4_6 p4_7))) (Eq.trans (congrFun'
      (congrFun (congrArg Hom.apply (Hom.copi_comp_single (id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i =>
      instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
      (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal X J) (id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => Hom X X) (internalSpace Dyn) C.zoneSpace (fun i =>
      instLawElInternalSpaceDyn I) (fun i x => Hom.instLawZoneSpace) (fun i x => Hom.id X) fun J r x a => @legal_auto (Hom X X) C.zoneSpace Hom.instLawZoneSpace Hom.instAllLegal (Hom.id X) J))) ⊤) p4_7) (Hom.id_apply p4_7)))
      (eq_self p4_7)))
  rw [hd]
  unfold copow
  have h := a.pole_copi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hA' := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => p4_5 J)
    (hα := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (hf := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Hom.id X) J) (fun _ : I => a) (fun _ => Hom.id X) k
  rw [Scale.sum_const (I:=I) (a.pole a (Hom.id X) k)] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6
   let q2 := Scale.v t.h
   have q3 := @legal_hot G κC C κH H t W X X' a
   have q4 := @copow._proof_1 G κC C X I
   have q5 := @copow._proof_2 G κH H X' I
   have q6 := @copow._proof_3 G κC C κH H t W X X' I a
   let q7 := Scale.R.val (pole (have this := q3; pi (fun x => a) q4 (q5 this) q6) a (Hom.copi fun x => Hom.id X) k)
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := 0 - q7
   let q12 := max q11 0
   let q13 := Tropic.Op.sub q10 q12 q11
   have q22 := fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q14.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q18 : Plot q17) => @legal_auto _ _ _ (@Obj.instAllLegal G κC C) X q15 :);
     (@plot_fun q14 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κC C) (@zoneSpace G κC C))) (fun i => instLawElInternalSpaceDyn I)
        (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X) q20 :)
   have q30 := fun (q23 : Probe) => have q28 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q23.obj)) (q26 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q27 : Plot q26) => qi6 q24 :);
     (@plot_fun q23 (fun i => NSA.Obj.El I) (fun i x => HPrime → HX.Obj H) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H)
        (@zoneSpace G κH H)))) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawForallHom) (fun i x => X') q28 :)
   have q39 := fun (q31 : Probe) => have q37 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q31.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q35 : Plot q34) => @legal_auto _ _ _ (@allLegal G κC C κH H t W X X') a q32 :);
     (@plot_fun q31 (fun i => NSA.Obj.El I) (fun i x => W.Bundle X X') (internalSpace Dyn) W.space (fun i => instLawElInternalSpaceDyn I) (fun i x => W.law X X') (fun i x => a) q37 :)
   let q40 : (Hy ℝ) := hnatCast (hcard I)
   let q41 := Scale.R.val (pole (pi (fun x => a) q22 q30 q39) a (Hom.copi fun x => Hom.id X) k) - Scale.R.val (Scale.res G q40 * pole a a (Hom.id X) k)
   let q42 := max q41 0
   let q43 := Tropic.Step.one q10
   let q44 := q7 - 0
   let q45 := Scale.R.val (Scale.res G q40)
   let q46 := Scale.R.val (pole a a (Hom.id X) k)
   let q47 := q45 * q46
   let q48 := Tropic.Step.zero q10
   let q49 := Tropic.Op.sub q10 q12 q48
   let q50 := q40 - q45
   let q51 : (Tropic.Basis q10) := { base := 21, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q42) fun h => q43) (Tropic.fork q10 2 (fun h => q44) fun h => q7)) (Tropic.fork q10 5
                                       (Tropic.fork q10 4 (fun h => q13) fun h => q41) (Tropic.fork q10 6 (fun h => q47) (Tropic.fork q10 7 (fun h => Tropic.Op.sub q10 q42 q41) fun h => q11)))) (Tropic.fork q10 13 (Tropic.fork q10 10
     (Tropic.fork q10 9 (fun h => q48) fun h => q12) (Tropic.fork q10 11 (fun h => q49) (Tropic.fork q10 12 (fun h => q46 - 0) fun h => q46))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => q45) fun h => q40) (Tropic.fork q10 16
     (fun h => q50) (Tropic.fork q10 17 (fun h => Scale.v G) fun h => Tropic.Step.cost q10 (Scale.v G))))) }
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q51 5 q41 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Tropic.Op.subRow q10 q7 q47)
   have q53 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q51 _ _ (@Tropic.spot_intro q10 q51 7 _ 21 rfl rfl) q41 _ (Tropic.spot_intro q10 q51 5 q41 21 rfl rfl) q42 _ (@Tropic.spot_intro q10 q51 0 q42 21 rfl rfl)
     (@Tropic.Op.subRow q10 q42 q41))
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q51 8 q11 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) (Tropic.Op.subRow q10 q48 q7)
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q51 11 q49 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) (Tropic.Op.subRow q10 q12 q48)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 q13 _ (@Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q11 _ (Tropic.spot_intro q10 q51 8 q11 21 rfl rfl) q12 _
     (@Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) (@Tropic.Op.subRow q10 q12 q11))) _ q55
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q53) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q56)
   let q60 := Tropic.Mag.join q10 (Scale.v G) q2
   have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q60)
   have q63 := @pole_nonneg _ _ _ _ _ _ _ X X X' X' a a qi2 qi3 (Hom.id X) k
   have q64 := @Iff.mp _ (¬Tropic.Cmp q10 q2 q43 (max (0 - q46) 0)) (@Iff.refl _) q63
   have q65 := Tropic.checked q10 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 15))))) 21 rfl rfl
   have q67 := Tropic.spot_intro q10 q51 17 (Scale.v G) 21 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q10 q2 (Scale.v G) q43) (Iff.refl (¬Grow q2 (Scale.v G) 1)) (@And.right _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl)
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q69) _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.marked q10 q51 q60 _ _ (@Tropic.spot_intro q10 q51 18 _ 21 rfl rfl) (@Tropic.Mag.leftMark q10 q60 _ q2
     (Tropic.Mag.rootMark q10 q60))) _ (@Tropic.Mag.weak q10 q51 q60 _ _ _ q67 _ _ (@Tropic.spot_intro q10 q51 18 _ 21 rfl rfl) (@Tropic.Step.cost_lb q10 _) (@Tropic.Step.cmp_z q10 q2 _ q43 q68) (@Tropic.Mag.twoMark q10 q60)))
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) _ _ q67 q68 (Tropic.Step.cmp_z _ _ _ _ q64) _ q70 (@Tropic.checked q10 q51 _ 21 rfl rfl)
   have q73 := fun (q59 : ¬Tropic.Cmp q10 (Scale.v G) q40 q43) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Scale.small_mod _ _ this)
     (Tropic.Step.cmp_z _ _ _ _ q59) q61 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) q59 (Tropic.Step.cmp_z _ _ _ _ q64) _ q62 q65 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) :)
   have q74 := Tropic.Op.impApp _ _ (@Scale.res_approx G q40) (Classical.byContradiction q73)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q43 q50) (@Iff.refl _) q74
   let q77 := Tropic.Step.two q10
   have q78 := Tropic.Lin.ofZero _ _ false q45 _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 q50 _ (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) q45 _ (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q40 _
     (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) (@Tropic.Op.subRow q10 q40 q45)))
   have q81 := Tropic.Lin.ofZero _ _ false q46 _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) q48 _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) q46 _
     (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) (@Tropic.Op.subRow q10 q46 q48)))
   have q82 := Tropic.Lin.ofGood _ _ false q46 false _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) rfl
   have q87 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzNeg q10 q51 _ (@Tropic.Lin.radd q10 q51 q13 _ (@Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q11 _ (Tropic.spot_intro q10 q51 8 q11 21 rfl rfl) q12 _
     (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) (@Tropic.Op.subRow q10 q12 q11)))
   have q88 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) rfl
   have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q87) (Tropic.Pack.spot (Nat.pow 21 9)) q88
   have q92 := Tropic.Lin.ofGood _ _ false q44 true _ _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) rfl
   have q145 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q10 q51 7 _ 21 rfl rfl) (Tropic.Op.maxX q10 q41 q48)
   have q156 := @Iff.mp _ (¬Tropic.Cmp q10 q2 q43 q42) (@Iff.refl _) h
   have q157 := Tropic.checked q10 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) 21 rfl rfl
   have q159 := fun (q1 : ¬AlmostEq q2 q7 0) => have q97 := (fun (q96 : ¬Tropic.Cmp q10 q2 q43 q44) => q1 (@Iff.mpr _ _ (@Iff.refl _) q96) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97)
     (Tropic.Step.cmp_z _ _ _ _ q64) :); have q100 := (fun (q91 : ¬Tropic.Cmp q10 q77 q44 q7) => have q93 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q91 :); have q94 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q92 (Tropic.Pack.spot (Nat.pow 21 3)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q51 _ q44 _ (@Tropic.Lin.radd q10 q51 q44 _
     (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q48 _ (Tropic.spot_intro q10 q51 9 q48 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (@Tropic.Op.subRow q10 q7 q48))) _ q94 :); (Tropic.Lin.finish q10 q51 false q44 false
     (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.spot (Nat.pow 21 3)))) q95 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q98 :) :);
     have q101 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) q98 :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl)
     (Classical.byContradiction q97) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.rootMark q10 q2) :); have q105 := (fun (q90 : Tropic.Cmp q10 q77 q7 q12) => have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q10 q51 q2 _
     (@Tropic.Mag.weak q10 q51 q2 q77 q44 _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98 (@Tropic.Mag.twoMark q10 q2)) _
     (@Tropic.Mag.weak q10 q51 q2 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q12 _ (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) q90 q101 (@Tropic.Mag.twoMark q10 q2))) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_nonneg G κC C κH H t W _ X _ X' _ a qi2 qi3 _ k)) (Tropic.Step.cmp_link _ _ _ _ q90 q101) _ q103
     (@Tropic.checked q10 q51 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q51 10 q12 21 rfl rfl) q105 :); have q110 := (fun
     (q86 : ¬Tropic.Cmp q10 q77 q7 q13) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q86 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10))) q106 (Tropic.Pack.spot (Nat.pow 21 4)) q107 :); (Tropic.Lin.finish q10 q51 false q7 false (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))
     (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q108) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q101 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q101 :); have q139 := (fun
     (q58 : Tropic.Promo q10 true q13 q47) => have q113 := (fun (q85 : Tropic.Good q10 false false q46) => Tropic.Step.cmp_link _ q77 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (Tropic.Step.prod_right q10 q45 q46 q47 rfl q85) :);
     have q115 := (fun (q80 : ¬Tropic.Cmp q10 q77 q46 (q46 - 0)) => have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) q80 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 21 9)) q82 (Tropic.Pack.spot (Nat.pow 21 12)) q83 :); (Tropic.Lin.finish q10 q51 false q46 false (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot
     (Nat.pow 21 12)))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q84) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q113 :) :); have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q113 :); have q119 := (fun
     (q117 : Tropic.Good q10 false false q45) => Tropic.Step.cmp_link _ q77 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (Tropic.Step.prod_left q10 q45 q46 q47 rfl q117) :); have q123 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q10 q51 q2 q77 q46 _ (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) (Classical.byContradiction q115) q113 (@Tropic.Mag.twoMark q10 q2)) _ (@Tropic.Mag.plus q10 q51 q2 _
     (@Tropic.Mag.weak q10 q51 q2 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) (Classical.byContradiction q110) q101 (@Tropic.Mag.twoMark q10 q2)) _
     (@Tropic.Mag.weak q10 q51 q2 q77 q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q47 _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (@Tropic.Mag.twoMark q10 q2))) :); have q126 := (fun
     (q79 : Tropic.Cmp q10 q77 q45 q40) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Scale.small_mod _ _ this)
     (Tropic.Step.cmp_link _ _ _ _ q79 q119) (Tropic.Mag.rootMark q10 q2) :); have q121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q51 q2 _ (@Tropic.Mag.ofMul q10 q51 q45 _ (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q46 _
     (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) q47 _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q77 q13 q47 (Tropic.Step.promo_cmp _ _ _ _ q58) q111))) _ q120 :); have q122 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q10 q51 q2 _ (@Tropic.Mag.ofUnit q10 q51 q2 _ (@Tropic.Mag.negUnit q10 q51 _ q69)) _ q102) _ q121 :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q51 q2 _ (@Tropic.Mag.weak q10 q51 q2 q77 q44 _
     (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98 (@Tropic.Mag.twoMark q10 q2)) _ (@Tropic.Mag.weak q10 q51 q2 q77 q45 _
     (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q40 _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) q79 q119 (@Tropic.Mag.twoMark q10 q2))) _ q123 :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_id G κC C κH H t W X X' a qi2 qi3 k)) q116 _ (Tropic.Mag.plus _ _ _ _ q122 _ q124)
     (@Tropic.checked q10 q51 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q125 :) :); have q127 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q51 15 q40 21 rfl rfl) q126 :); have q131 := (fun
     (q76 : ¬Tropic.Cmp q10 q77 q45 q50) => have q128 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) q76 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 15))) q127 (Tropic.Pack.spot (Nat.pow 21 16)) q128 :); (Tropic.Lin.finish q10 q51 false q45 true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
     (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q129) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q119 :) :); have q132 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q131) q119 :);
     have q133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q51 q60 _ (@Tropic.Mag.ofMul q10 q51 q45 _ (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q46 _ (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) q47 _
     (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q77 q13 q47 (Tropic.Step.promo_cmp _ _ _ _ q58) q111))) _ (@Tropic.Mag.strong q10 q51 q60 q2 _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl) q43 _
     (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@pole_id G κC C κH H t W X X' a qi2 qi3 k)) q116) :); have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.ofUnit q10 q51 q60 _
     (@Tropic.Mag.negUnit q10 q51 _ q69)) _ (@Tropic.Mag.weak q10 q51 q60 q2 q43 _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) q44 _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) (Classical.byContradiction q97)
     (Tropic.Step.cmp_z _ _ _ _ q64) q61)) _ q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q51 q60 q77 q46 _ (Tropic.spot_intro q10 q51 13 q46 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q51 12 _ 21 rfl rfl)
     (Classical.byContradiction q115) q113 (@Tropic.Mag.twoMark q10 q60)) _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.weak q10 q51 q60 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q13 _
     (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) (Classical.byContradiction q110) q101 (@Tropic.Mag.twoMark q10 q60)) _ (@Tropic.Mag.weak q10 q51 q60 q77 q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q47 _
     (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) q111 (@Tropic.Mag.twoMark q10 q60))) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q51 q60 _ (@Tropic.Mag.weak q10 q51 q60 q77 q44 _
     (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98 (@Tropic.Mag.twoMark q10 q60)) _ (@Tropic.Mag.weak q10 q51 q60 q77 q45 _
     (Tropic.spot_intro q10 q51 14 q45 21 rfl rfl) q50 _ (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) (Classical.byContradiction q131) q119 (@Tropic.Mag.twoMark q10 q60))) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q51 16 q50 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) q75 q132 _ (Tropic.Mag.plus _ _ _ _ q134 _ q136) (@Tropic.checked q10 q51 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q137 q71) :) :); have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q51 6 q47 21 rfl rfl) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q57)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q140 :); have q143 := (Tropic.Step.of_zero _ q49 true (Tropic.Op.maxComp q10 q11 q48 q111) :); have q144 := (Tropic.Lin.ofGood q10 q51 true q13 true q49 (Tropic.Pack.spot
     (Nat.pow 21 11)) (Tropic.spot_intro q10 q51 11 q49 21 rfl rfl) q143 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q144 :); have q151 := (fun
     (q148 : Tropic.Good q10 true true q13) => have q149 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q10 q11 q48) q148 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q101 q149 :) :); have q153 := (fun
     (q8 : ¬Tropic.Promo q10 true q13 q42) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q51 0 q42 21 rfl rfl) q8 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0))) q142 _ q146 :); (Tropic.Lin.finish q10 q51 true q13 true (Tropic.Pack.spot (Nat.pow 21 4)) (@Tropic.spot_intro q10 _ 4 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))))
     (Tropic.Lin.plus _ _ _ _ _ q141 _ q147) 0 (@Tropic.checked q10 q51 _ 21 rfl rfl) q151 :) :); have q154 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q153) :); have q155 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q10 q51 q2 _ q102 _ (@Tropic.Mag.weak q10 q51 q2 q77 q44 _ (Tropic.spot_intro q10 q51 2 q44 21 rfl rfl) q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) (Classical.byContradiction q100) q98
     (@Tropic.Mag.twoMark q10 q2))) _ (@Tropic.Mag.plus q10 q51 q2 _ (@Tropic.Mag.weak q10 q51 q2 q77 q7 _ (Tropic.spot_intro q10 q51 3 q7 21 rfl rfl) q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) (Classical.byContradiction q110) q101
     (@Tropic.Mag.twoMark q10 q2)) _ (@Tropic.Mag.weak q10 q51 q2 q77 q13 _ (Tropic.spot_intro q10 q51 4 q13 21 rfl rfl) q42 _ (Tropic.spot_intro q10 q51 0 q42 21 rfl rfl) q154 q111 (@Tropic.Mag.twoMark q10 q2))) :);
     have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q51 0 q42 21 rfl rfl) _ _ (Tropic.spot_intro q10 q51 1 q43 21 rfl rfl) q156 (Tropic.Step.cmp_link _ q77 _ _ q154 q111) _ q155 q157 :); (Tropic.Mag.finish _ _ q158 :)
   exact Classical.byContradiction q159)

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
