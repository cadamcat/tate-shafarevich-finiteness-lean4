-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

set_option synthInstance.maxSize 4096

universe u
open Growth IPred

namespace IPred
open Classical

variable {I : Obj.{u}} {G : Scale} [G.Small I]

def cost (f : I → G.R) (s : IPred I) : G.R :=
  Scale.sum fun i => if i ∈ s then f i else 0

theorem legal_cost :
    Legal (fun (I : Obj.{u}) [G.Small I] => cost (I:=I) (G:=G)) := by
  unfold cost; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
    (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun fun J_4 r_3 x_4 a => plot_ite (Plot.app
    (legal_truth J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
    (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto (fixed Prop) J_4)) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_4)
    (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›) (legal_auto 0 J_4))

@[simp] theorem cost_fullP (f : I → G.R) : cost f fullP = Scale.sum f := by
  simp [cost]



@[simp] theorem cost_emptyP (f : I → G.R) : cost f emptyP = 0 := by
  simp [cost]

theorem cost_plus {s : IPred I} {i : I} (hi : i ∉ s)
    (f : I → G.R) (hf : Legal f) :
    cost f (plus i s) = cost f s + f i := by
  have h := Scale.sum_add
    (f:=fun j => if j ∈ s then f j else 0)
    (g:=fun j => if i = j then f i else 0)
    (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const s J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›) (legal_auto 0 J))
      (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto I J)) (legal_auto i J)) ‹Plot x›) (legal_auto (f i) J) (legal_auto 0 J))
  unfold cost
  rw [Scale.sum_spike] at h
  rw [← h]
  congr 1; funext j
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj, Ne.symm hj]

end IPred

variable {I : Obj.{u}} {G g : Scale} [G.Small I]


theorem ipred_le_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) ≤ₐ[g.v] μ s + f i)
    (hμ : Legal μ) (hf : Legal f) :
    μ fullP ≤ₐ[g.v] μ emptyP + Scale.sum f := by
  have hk := ipred_telescope_thru (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hμ J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J) (legal_auto I J)) (plot_proof
    fun i => ‹Scale.Small G I›)) (hf J)) ‹Plot x›)) hg (fun s => μ s - cost f s) (fun s i hi => by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Scale.R.val (μ (plus i s) - cost f (plus i s))
     let q3 := cost f s
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Scale.R.val (cost f (plus i s))
     have q7 := Tropic.Op.subRow q5 (Scale.R.val (μ (plus i s))) q6
     let q8 := q2 - Scale.R.val (μ s - q3)
     let q9 := max q8 0
     let q10 := Tropic.Op.sub q5 q9 (Tropic.Step.zero q5)
     let q11 := max (Scale.R.val (μ (plus i s)) - (Scale.R.val (μ s) + Scale.R.val (f i))) 0
     let q12 := Tropic.Step.one q5
     let q13 : (Tropic.Basis q5) := { base := 37, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (μ (plus i s)) - q6) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.R.val (μ (plus i s)))
                                        fun h => Scale.R.val (μ s) - Scale.R.val q3)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Scale.R.val q3) fun h => Scale.R.val (μ s)) (Tropic.fork q5 6 (fun h => q8) (Tropic.fork q5 7 (fun h =>
                                        Tropic.Op.sub q5 q9 q8) fun h => q9)))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q10) fun h => Tropic.Step.zero q5) (Tropic.fork q5 11 (fun h => Scale.R.val (f i))
       (Tropic.fork q5 12 (fun h => Scale.R.val q3 + Scale.R.val (f i)) fun h => Tropic.Op.sub q5 q6 (Scale.R.val q3 + Scale.R.val (f i))))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => Scale.R.val (μ s) + Scale.R.val (f i)) fun h =>
       Scale.R.val (μ (plus i s)) - (Scale.R.val (μ s) + Scale.R.val (f i))) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 q11 (Scale.R.val (μ (plus i s)) - (Scale.R.val (μ s) + Scale.R.val (f i)))) (Tropic.fork q5 17 (fun h => q11)
       fun h => q12)))) }
     have q14 := Tropic.spot_intro q5 q13 0 (Scale.R.val (μ (plus i s)) - q6) 37 rfl rfl
     have q15 := Tropic.spot_intro q5 q13 2 (Scale.R.val (μ (plus i s))) 37 rfl rfl
     have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 1 q6 37 rfl rfl) _ _ q15 q7
     have q17 := Tropic.spot_intro q5 q13 3 (Scale.R.val (μ s) - Scale.R.val q3) 37 rfl rfl
     have q18 := Tropic.spot_intro q5 q13 4 (Scale.R.val q3) 37 rfl rfl
     have q19 := Tropic.spot_intro q5 q13 5 (Scale.R.val (μ s)) 37 rfl rfl
     have q20 := Tropic.Op.subRow q5 (Scale.R.val (μ s)) (Scale.R.val q3)
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 37 rfl rfl) q8 _ (@Tropic.spot_intro q5 q13 6 q8 37 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 8 q9 37 rfl rfl)
       (@Tropic.Op.subRow q5 q9 q8)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 37 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 8 q9 37 rfl rfl)
       (@Tropic.Op.subRow q5 q9 _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q8 _ (@Tropic.spot_intro q5 q13 6 q8 37 rfl rfl) _ _ q17 _ _ q14 (@Tropic.Op.subRow q5 _ _))) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ q18 _ _ (@Tropic.spot_intro q5 q13 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 37 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q13 _
       (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 37 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 1 q6 37 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
     have q25 := Tropic.spot_intro q5 q13 11 (Scale.R.val (f i)) 37 rfl rfl
     have q26 := Tropic.spot_intro q5 q13 14 (Scale.R.val (μ s) + Scale.R.val (f i)) 37 rfl rfl
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 15 _ 37 rfl rfl) _ _ q26 _ _ q15 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _
       (@Tropic.spot_intro q5 q13 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 15 _ 37 rfl rfl) q11 _ (@Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) (@Tropic.Op.subRow q5 q11 _)))
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q25 _ _ q26 rfl) _ q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q28)
     have q30 := Tropic.spot_intro q5 q13 10 (Tropic.Step.zero q5) 37 rfl rfl
     have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q34 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) _ _ q30 q9 _ (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) (@Tropic.Op.subRow q5 q9 _)))
     have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q12 q11) (@Iff.refl _) (h _ _ hi)
     have q50 := Tropic.Op.eqSub q5 q6 (Scale.R.val q3 + Scale.R.val (f i))
     have q52 := @cost_plus _ _ qi1 _ _ hi _ (fun (q51 : Probe) => hf q51)
     have q53 := Iff.mp (@RTrop.eq G (cost f (plus i s)) (q3 + f i)) q52
     have q54 := @Iff.mp (q6 = Scale.R.val (q3 + f i)) (Tropic.Good q5 false false (Tropic.Op.sub q5 q6 (Scale.R.val q3 + Scale.R.val (f i)))) q50 q53
     have q55 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q13 13 _ 37 rfl rfl) (Tropic.Step.of_zero _ _ false q54)
     have q64 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q13 16 _ 37 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     have q72 := fun (q1 : ¬AlmostLE (Scale.v g) q2 (Scale.R.val (μ s - q3))) => have q38 := (fun (q37 : ¬Tropic.Cmp q5 (Scale.v g) q12 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q39) :); have q42 := (fun (q33 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q9 q10) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) q33 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q30 rfl) (Tropic.Pack.spot (Nat.pow 37 9)) q35 :);
       (Tropic.Lin.finish q5 q13 false q9 false (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9))
       (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q36) 0
       (@Tropic.checked q5 q13 _ 37 rfl rfl) q40 :) :); have q45 := (fun (q32 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q8)) => have q43 := (Tropic.Op.maxComp q5 q8 (Tropic.Step.zero q5) q32 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q42) q40 q43 :) :); have q46 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q45) :); have q47 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 37 rfl rfl) q46 :);
       have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q30 q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q10 _ q29) _ q48 :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q40 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 18 q12 37 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q62 := (fun (q56 : Tropic.Promo q5 true q10 q11) =>
       have q58 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) q57 :); have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ _ q9 _
       (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) (Classical.byContradiction q42) q40 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ _ q10 _
       (Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) q57 (@Tropic.Mag.twoMark q5 _))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) _ _ (Tropic.spot_intro q5 q13 18 q12 37 rfl rfl) q39 q58 _ q60 (@Tropic.checked q5 q13 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) q62 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q63 (Tropic.Pack.spot (Nat.pow 37 16)) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 37 13)) q55 _ q65 :); have q70 := (fun (q67 : Tropic.Good q5 true true q10) => have q68 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q8 (Tropic.Step.zero q5)) q67 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q42) q40 q68 :) :); (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 37 9)) (@Tropic.spot_intro _ _ 9 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 37 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 37 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 11)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 11)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 14)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.spot (Nat.pow 37 16)))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q49 _ q66) 0 (@Tropic.checked q5 q13 _ 37 rfl rfl) q70 :)
     exact Classical.byContradiction q72))
  rw [cost_fullP, cost_emptyP f] at hk
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.R.val (μ fullP) - (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f))
   let q5 := max q4 0
   let q6 := Tropic.Op.sub q3 q5 (Tropic.Step.zero q3)
   let q7 := @Tropic.Basis.mk q3 (nat_lit 31) (@Tropic.fork q3 (nat_lit 6) (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Scale.R.val (μ emptyP)) (Tropic.fork q3 1 (fun h => Scale.R.val (Scale.sum f)) fun h => Scale.R.val
     (μ emptyP) + Scale.R.val (Scale.sum f))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => q4) fun h => Scale.R.val (μ fullP)) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q5))) (@Tropic.fork q3 (nat_lit 10)
     (@Tropic.fork q3 (nat_lit 8) (Tropic.fork q3 7 (fun h => q6) fun h => Tropic.Step.zero q3) (@Tropic.fork q3 (nat_lit 9) (fun h => Scale.R.val (μ fullP) - Scale.R.val (Scale.sum f)) (fun (x20 : ℕ) => @HSub.hSub (Obj.El (fixed ℝ))
     (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val (μ emptyP)) (@Scale.R.val G 0)))) (Tropic.fork q3 12 (Tropic.fork q3 11 (fun h => Scale.R.val (μ fullP - Scale.sum f) - Scale.R.val (μ emptyP - 0)) fun h => Tropic.Op.sub q3 (max
     (Scale.R.val (μ fullP - Scale.sum f) - Scale.R.val (μ emptyP - 0)) 0) (Scale.R.val (μ fullP - Scale.sum f) - Scale.R.val (μ emptyP - 0))) (Tropic.fork q3 13 (fun h => max (Scale.R.val (μ fullP - Scale.sum f) - Scale.R.val
     (μ emptyP - 0)) 0) fun h => Tropic.Step.one q3))))
   have q8 := Tropic.spot_intro q3 q7 0 (Scale.R.val (μ emptyP)) 31 rfl rfl
   have q9 := Tropic.spot_intro q3 q7 1 (Scale.R.val (Scale.sum f)) 31 rfl rfl
   have q10 := Tropic.spot_intro q3 q7 2 (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f)) 31 rfl rfl
   have q11 := @Eq.refl (Hy ℝ) (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f))
   have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11)
   have q13 := Tropic.spot_intro q3 q7 4 (Scale.R.val (μ fullP)) 31 rfl rfl
   have q14 := Tropic.Op.subRow q3 (Scale.R.val (μ fullP)) (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f))
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 3 q4 31 rfl rfl) _ _ q10 _ _ q13 q14
   have q16 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 5 _ 31 rfl rfl) q4 _ (Tropic.spot_intro q3 q7 3 q4 31 rfl rfl) q5 _ (@Tropic.spot_intro q3 q7 6 q5 31 rfl rfl) (@Tropic.Op.subRow q3 q5 q4)) _
     (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 7 q6 31 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 8 _ 31 rfl rfl) q5 _ (@Tropic.spot_intro q3 q7 6 q5 31 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
   have q18 := Tropic.spot_intro q3 q7 9 (Scale.R.val (μ fullP) - Scale.R.val (Scale.sum f)) 31 rfl rfl
   have q19 := Tropic.Op.subRow q3 (Scale.R.val (μ fullP)) (Scale.R.val (Scale.sum f))
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q9 _ _ q13 q19) _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 10 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 8 _ 31 rfl rfl) _ _ q8
     (@Tropic.Op.subRow q3 _ _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 10 _ 31 rfl rfl) _ _ q18 (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.rzNeg q3 q7 _
     (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 13 _ 31 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q23 := Tropic.spot_intro q3 q7 8 (Tropic.Step.zero q3) 31 rfl rfl
   have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
   have q25 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q23 q24) 2
   have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q22) _ q25
   have q29 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 7 q6 31 rfl rfl) _ _ q23 q5 _ (Tropic.spot_intro q3 q7 6 q5 31 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
   have q43 := Tropic.spot_intro q3 q7 14 (Tropic.Step.one q3) 31 rfl rfl
   have q49 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q3 q7 12 _ 31 rfl rfl) (@Tropic.Op.maxX q3 _ _)
   have q57 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (μ fullP)) (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f))) => have q33 := (fun (q32 : ¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) q5) => q1 (@Iff.mpr _ _
     (@Iff.refl _) q32) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) hk)) :); have q36 := (fun (q28 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q6) =>
     have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q7 7 q6 31 rfl rfl) q28 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q23 rfl)
     (Tropic.Pack.spot (Nat.pow 31 7)) q30 :); (Tropic.Lin.finish q3 q7 false q5 false (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro q3 q7 6 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 7))))
     (Tropic.Lin.plus _ _ _ _ _ q29 _ q31) 0 (@Tropic.checked q3 q7 _ 31 rfl rfl) q34 :) :); have q39 := (fun (q27 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => have q37 := (Tropic.Op.maxComp q3 q4 (Tropic.Step.zero q3) q27 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
     (@Tropic.spot_intro q3 q7 5 _ 31 rfl rfl) q40 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q3 q7 6 q5 31 rfl rfl) (Classical.byContradiction q33) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) hk))
     (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q47 := (fun (q42 : Tropic.Promo q3 true q6 (max (Scale.R.val (μ fullP - Scale.sum f) - Scale.R.val (μ emptyP - 0)) 0)) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _
     (@Tropic.Mag.plus q3 q7 _ _ (@Tropic.Mag.weak q3 q7 _ _ q5 _ (Tropic.spot_intro q3 q7 6 q5 31 rfl rfl) q6 _ (Tropic.spot_intro q3 q7 7 q6 31 rfl rfl) (Classical.byContradiction q36) q34 (@Tropic.Mag.twoMark q3 _)) _
     (@Tropic.Mag.weak q3 q7 _ _ q6 _ (Tropic.spot_intro q3 q7 7 q6 31 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 13 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q3 q6 _ _ q42) (@Tropic.Step.cmp_link q3 _ q5 q6 (Classical.byContradiction q36) q34)
     (@Tropic.Mag.twoMark q3 _))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q7 13 _ 31 rfl rfl) _ _ q43 (@Iff.mp _ _ (@Iff.refl _) hk) (@Tropic.Step.cmp_link q3 _ q6 _ (@Tropic.Step.promo_cmp q3 q6 _ _ q42)
     (@Tropic.Step.cmp_link q3 _ q5 q6 (Classical.byContradiction q36) q34)) _ q45 (@Tropic.checked q3 q7 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q3 q7 13 _ 31 rfl rfl) q47 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q48 (Tropic.Pack.spot (Nat.pow 31 12)) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q41 _ q50 :); have q55 := (fun (q52 : Tropic.Good q3 true true q6) => have q53 := (Tropic.Step.sign_zero _ q6 (Tropic.Op.maxY q3 q4 (Tropic.Step.zero q3)) q52 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q53 :) :); (Tropic.Lin.finish q3 q7 true q6 true (Tropic.Pack.spot (Nat.pow 31 7)) (@Tropic.spot_intro _ _ 7 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                                                                     (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                     (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot
                                                                                     (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 8)) 2)) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.spot
                                                                                     (Nat.pow 31 12))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q51) 0 (@Tropic.checked q3 q7 _ 31 rfl rfl) q55 :)
   exact Classical.byContradiction q57)

theorem ipred_ge_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ s + f i ≤ₐ[g.v] μ (plus i s))
    (hμ : Legal μ) (hf : Legal f) :
    μ emptyP + Scale.sum f ≤ₐ[g.v] μ fullP := by
  have hk := ipred_telescope_thru (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›))
                                              (hf J)) ‹Plot x›)) (Plot.app (hμ J) ‹Plot x›)) hg (fun s => cost f s - μ s) (fun s i hi => by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Scale.R.val (cost f (plus i s) - μ (plus i s))
     let q3 := cost f s
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Scale.R.val (cost f (plus i s))
     have q7 := Tropic.Op.subRow q5 q6 (Scale.R.val (μ (plus i s)))
     let q8 := q2 - Scale.R.val (q3 - μ s)
     let q9 := max q8 0
     let q10 := Tropic.Op.sub q5 q9 (Tropic.Step.zero q5)
     let q11 := max (Scale.R.val (μ s) + Scale.R.val (f i) - Scale.R.val (μ (plus i s))) 0
     let q12 := Tropic.Step.one q5
     let q13 : (Tropic.Basis q5) := { base := 37, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6 - Scale.R.val (μ (plus i s))) fun h => Scale.R.val (μ (plus i s))) (Tropic.fork q5 2 (fun h => q6)
                                        fun h => Scale.R.val q3 - Scale.R.val (μ s))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Scale.R.val (μ s)) fun h => Scale.R.val q3) (Tropic.fork q5 6 (fun h => q8) (Tropic.fork q5 7 (fun h =>
                                        Tropic.Op.sub q5 q9 q8) fun h => q9)))) (Tropic.fork q5 13 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q10) fun h => Tropic.Step.zero q5) (Tropic.fork q5 11 (fun h => Scale.R.val (f i))
       (Tropic.fork q5 12 (fun h => Scale.R.val q3 + Scale.R.val (f i)) fun h => Tropic.Op.sub q5 q6 (Scale.R.val q3 + Scale.R.val (f i))))) (Tropic.fork q5 15 (Tropic.fork q5 14 (fun h => Scale.R.val (μ s) + Scale.R.val (f i)) fun h =>
       Scale.R.val (μ s) + Scale.R.val (f i) - Scale.R.val (μ (plus i s))) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 q11 (Scale.R.val (μ s) + Scale.R.val (f i) - Scale.R.val (μ (plus i s)))) (Tropic.fork q5 17 (fun h => q11) fun h =>
       q12)))) }
     have q14 := Tropic.spot_intro q5 q13 0 (q6 - Scale.R.val (μ (plus i s))) 37 rfl rfl
     have q15 := Tropic.spot_intro q5 q13 1 (Scale.R.val (μ (plus i s))) 37 rfl rfl
     have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q5 q13 2 q6 37 rfl rfl) q7
     have q17 := Tropic.spot_intro q5 q13 3 (Scale.R.val q3 - Scale.R.val (μ s)) 37 rfl rfl
     have q18 := Tropic.spot_intro q5 q13 4 (Scale.R.val (μ s)) 37 rfl rfl
     have q19 := Tropic.spot_intro q5 q13 5 (Scale.R.val q3) 37 rfl rfl
     have q20 := Tropic.Op.subRow q5 (Scale.R.val q3) (Scale.R.val (μ s))
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 37 rfl rfl) q8 _ (@Tropic.spot_intro q5 q13 6 q8 37 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 8 q9 37 rfl rfl)
       (@Tropic.Op.subRow q5 q9 q8)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 37 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 8 q9 37 rfl rfl)
       (@Tropic.Op.subRow q5 q9 _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q8 _ (@Tropic.spot_intro q5 q13 6 q8 37 rfl rfl) _ _ q17 _ _ q14 (@Tropic.Op.subRow q5 _ _))) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 15 _ 37 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q13 14 _ 37 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q13 _
       (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 15 _ 37 rfl rfl) q11 _ (@Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) (@Tropic.Op.subRow q5 q11 _)))
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ q18 _ _ (@Tropic.spot_intro q5 q13 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 14 _ 37 rfl rfl) rfl)) _ q24
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ q19 _ _ (@Tropic.spot_intro q5 q13 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q13 _ _
       (@Tropic.spot_intro q5 q13 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 37 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 2 q6 37 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q25
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23) _ q26
     have q28 := Tropic.spot_intro q5 q13 10 (Tropic.Step.zero q5) 37 rfl rfl
     have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q32 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) _ _ q28 q9 _ (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) (@Tropic.Op.subRow q5 q9 _)))
     have q37 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q12 q11) (@Iff.refl _) (h _ _ hi)
     have q48 := Tropic.Op.eqSub q5 q6 (Scale.R.val q3 + Scale.R.val (f i))
     have q50 := @cost_plus _ _ qi1 _ _ hi _ (fun (q49 : Probe) => hf q49)
     have q51 := Iff.mp (@RTrop.eq G (cost f (plus i s)) (q3 + f i)) q50
     have q52 := @Iff.mp (q6 = Scale.R.val (q3 + f i)) (Tropic.Good q5 false false (Tropic.Op.sub q5 q6 (Scale.R.val q3 + Scale.R.val (f i)))) q48 q51
     have q53 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q13 13 _ 37 rfl rfl) (Tropic.Step.of_zero _ _ true q52)
     have q62 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q13 16 _ 37 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     have q70 := fun (q1 : ¬AlmostLE (Scale.v g) q2 (Scale.R.val (q3 - μ s))) => have q36 := (fun (q35 : ¬Tropic.Cmp q5 (Scale.v g) q12 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37) :); have q40 := (fun (q31 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q9 q10) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) q31 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q28 rfl) (Tropic.Pack.spot (Nat.pow 37 9)) q33 :);
       (Tropic.Lin.finish q5 q13 false q9 false (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9))
       (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q34) 0
       (@Tropic.checked q5 q13 _ 37 rfl rfl) q38 :) :); have q43 := (fun (q30 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q8)) => have q41 := (Tropic.Op.maxComp q5 q8 (Tropic.Step.zero q5) q30 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q40) q38 q41 :) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 37 rfl rfl) q44 :);
       have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q10 _ q27) _ q46 :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 18 q12 37 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q60 := (fun (q54 : Tropic.Promo q5 true q10 q11) =>
       have q56 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q55 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ _ q9 _
       (Tropic.spot_intro q5 q13 8 q9 37 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ _ q10 _
       (Tropic.spot_intro q5 q13 9 q10 37 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q55 (@Tropic.Mag.twoMark q5 _))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) _ _ (Tropic.spot_intro q5 q13 18 q12 37 rfl rfl) q37 q56 _ q58 (@Tropic.checked q5 q13 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 17 q11 37 rfl rfl) q60 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q61 (Tropic.Pack.spot (Nat.pow 37 16)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) q53 _ q63 :); have q68 := (fun (q65 : Tropic.Good q5 true true q10) => have q66 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q8 (Tropic.Step.zero q5)) q65 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 q66 :) :); (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 37 9)) (@Tropic.spot_intro _ _ 9 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
                                                                                       (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9))
                                                                                       (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot
                                                                                       (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.spot (Nat.pow 37 16)))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q47 _ q64) 0 (@Tropic.checked q5 q13 _ 37 rfl rfl) q68 :)
     exact Classical.byContradiction q70))
  rw [cost_fullP, cost_emptyP f] at hk
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f) - Scale.R.val (μ fullP)
   let q5 := max q4 0
   let q6 := Tropic.Op.sub q3 q5 (Tropic.Step.zero q3)
   let q7 := @Tropic.Basis.mk q3 (nat_lit 29) (@Tropic.fork q3 (nat_lit 6) (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Scale.R.val (μ emptyP)) (Tropic.fork q3 1 (fun h => Scale.R.val (Scale.sum f)) fun h => Scale.R.val
     (μ emptyP) + Scale.R.val (Scale.sum f))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => q4) fun h => Scale.R.val (μ fullP)) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 q5 q4) fun h => q5))) (@Tropic.fork q3 (nat_lit 10)
     (@Tropic.fork q3 (nat_lit 8) (Tropic.fork q3 7 (fun h => q6) fun h => Tropic.Step.zero q3) (@Tropic.fork q3 (nat_lit 9) (fun h => Scale.R.val (Scale.sum f) - Scale.R.val (μ fullP)) (fun (x20 : ℕ) => @HSub.hSub (Obj.El (fixed ℝ))
     (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (μ emptyP))))) (Tropic.fork q3 12 (Tropic.fork q3 11 (fun h => Scale.R.val (Scale.sum f - μ fullP) - Scale.R.val (0 - μ emptyP)) fun h => Tropic.Op.sub q3 (max
     (Scale.R.val (Scale.sum f - μ fullP) - Scale.R.val (0 - μ emptyP)) 0) (Scale.R.val (Scale.sum f - μ fullP) - Scale.R.val (0 - μ emptyP))) (Tropic.fork q3 13 (fun h => max (Scale.R.val (Scale.sum f - μ fullP) - Scale.R.val
     (0 - μ emptyP)) 0) fun h => Tropic.Step.one q3))))
   have q8 := Tropic.spot_intro q3 q7 0 (Scale.R.val (μ emptyP)) 29 rfl rfl
   have q9 := Tropic.spot_intro q3 q7 1 (Scale.R.val (Scale.sum f)) 29 rfl rfl
   have q10 := Tropic.spot_intro q3 q7 2 (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f)) 29 rfl rfl
   have q11 := @Eq.refl (Hy ℝ) (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f))
   have q12 := Tropic.spot_intro q3 q7 4 (Scale.R.val (μ fullP)) 29 rfl rfl
   have q13 := Tropic.Op.subRow q3 (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f)) (Scale.R.val (μ fullP))
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 3 q4 29 rfl rfl) _ _ q12 _ _ q10 q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11) _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 5 _ 29 rfl rfl) q4 _ (Tropic.spot_intro q3 q7 3 q4 29 rfl rfl) q5 _ (@Tropic.spot_intro q3 q7 6 q5 29 rfl rfl) (@Tropic.Op.subRow q3 q5 q4)) _
     (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 7 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 8 _ 29 rfl rfl) q5 _ (@Tropic.spot_intro q3 q7 6 q5 29 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
   have q17 := Tropic.spot_intro q3 q7 9 (Scale.R.val (Scale.sum f) - Scale.R.val (μ fullP)) 29 rfl rfl
   have q18 := Tropic.Op.subRow q3 (Scale.R.val (Scale.sum f)) (Scale.R.val (μ fullP))
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q12 _ _ q9 q18) _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 10 _ 29 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q3 q7 8 _ 29 rfl rfl)
     (@Tropic.Op.subRow q3 _ _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 10 _ 29 rfl rfl) _ _ q17 (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.rzNeg q3 q7 _
     (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 13 _ 29 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q24 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 7 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 8 _ 29 rfl rfl) q5 _ (Tropic.spot_intro q3 q7 6 q5 29 rfl rfl)
     (@Tropic.Op.subRow q3 q5 _)))
   have q25 := Tropic.spot_intro q3 q7 8 (Tropic.Step.zero q3) 29 rfl rfl
   have q40 := Tropic.spot_intro q3 q7 14 (Tropic.Step.one q3) 29 rfl rfl
   have q46 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q3 q7 12 _ 29 rfl rfl) (@Tropic.Op.maxX q3 _ _)
   have q53 := fun (q1 : ¬AlmostLE (Scale.v g) (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f)) (Scale.R.val (μ fullP))) => have q29 := (fun (q28 : ¬Tropic.Cmp q3 (Scale.v g) (Tropic.Step.one q3) q5) => q1 (@Iff.mpr _ _
     (@Iff.refl _) q28) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) hk)) :); have q32 := (fun (q23 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q6) =>
     have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q7 7 q6 29 rfl rfl) q23 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q25 rfl)
     (Tropic.Pack.spot (Nat.pow 29 7)) q26 :); (Tropic.Lin.finish q3 q7 false q5 false (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro q3 q7 6 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))))
     (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q3 q7 _ 29 rfl rfl) q30 :) :); have q35 := (fun (q22 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => have q33 := (Tropic.Op.maxComp q3 q4 (Tropic.Step.zero q3) q22 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q30 q33 :) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
     (@Tropic.spot_intro q3 q7 5 _ 29 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q37 :);
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q3 q7 6 q5 29 rfl rfl) (Classical.byContradiction q29) (@Tropic.Step.cmp_z q3 _ _ _ (@Iff.mp _ _ (@Iff.refl _) hk)) (Tropic.Mag.rootMark q3 (Scale.v g)) :);
     have q44 := (fun (q39 : Tropic.Promo q3 true q6 (max (Scale.R.val (Scale.sum f - μ fullP) - Scale.R.val (0 - μ emptyP)) 0)) => have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q3 q7 _ _ (@Tropic.Mag.weak q3 q7 _ _ q5 _
     (Tropic.spot_intro q3 q7 6 q5 29 rfl rfl) q6 _ (Tropic.spot_intro q3 q7 7 q6 29 rfl rfl) (Classical.byContradiction q32) q30 (@Tropic.Mag.twoMark q3 _)) _ (@Tropic.Mag.weak q3 q7 _ _ q6 _ (Tropic.spot_intro q3 q7 7 q6 29 rfl rfl) _ _
     (@Tropic.spot_intro q3 q7 13 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q3 q6 _ _ q39) (@Tropic.Step.cmp_link q3 _ q5 q6 (Classical.byContradiction q32) q30) (@Tropic.Mag.twoMark q3 _))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q3 q7 13 _ 29 rfl rfl) _ _ q40 (@Iff.mp _ _ (@Iff.refl _) hk) (@Tropic.Step.cmp_link q3 _ q6 _ (@Tropic.Step.promo_cmp q3 q6 _ _ q39) (@Tropic.Step.cmp_link q3 _ q5 q6 (Classical.byContradiction q32) q30)) _ q42
     (@Tropic.checked q3 q7 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q7 13 _ 29 rfl rfl) q44 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 13))) q45 (Tropic.Pack.spot (Nat.pow 29 12)) q46 :); have q51 := (fun (q48 : Tropic.Good q3 true true q6) => have q49 := (Tropic.Step.sign_zero _ q6 (Tropic.Op.maxY q3 q4 (Tropic.Step.zero q3)) q48 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q30 q49 :) :); (Tropic.Lin.finish q3 q7 true q6 true (Tropic.Pack.spot (Nat.pow 29 7)) (@Tropic.spot_intro _ _ 7 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot
                                                                                     (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                     (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 29 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
                                                                                     (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 11)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q47) 0
                                                                                     (@Tropic.checked q3 q7 _ 29 rfl rfl) q51 :)
   exact Classical.byContradiction q53)

theorem ipred_eq_sum_thru (hg : g ≤ G) [g.Small I]
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) =ₐ[g.v] μ s + f i)
    (hμ : Legal μ) (hf : Legal f) :
    μ fullP =ₐ[g.v] μ emptyP + Scale.sum f := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (μ fullP) - q2
   let q6 := max q5 0
   let q7 := Tropic.Op.sub q4 q6 q5
   let q8 := Tropic.Step.zero q4
   let q9 := max (q2 - Scale.R.val (μ fullP)) 0
   let q10 := Tropic.Step.one q4
   let q11 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Scale.R.val (μ fullP)) (Tropic.fork q4 3 (fun h => q7) fun h => q6)))
                                      (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q6 q8) (Tropic.fork q4 6 (fun h => q8) fun h => q2 - Scale.R.val (μ fullP))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q9
     (q2 - Scale.R.val (μ fullP))) (Tropic.fork q4 9 (fun h => q9) fun h => q10))) }
   have q12 := Tropic.spot_intro q4 q11 2 (Scale.R.val (μ fullP)) 21 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q2 21 rfl rfl) _ _ q12 (Tropic.Op.subRow q4 (Scale.R.val (μ fullP)) q2)
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 q6 21 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
   have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 7 _ 21 rfl rfl) _ _ q12 q2 _ (Tropic.spot_intro q4 q11 1 q2 21 rfl rfl) (@Tropic.Op.subRow q4 q2 _)) _ (@Tropic.Lin.rzNeg q4 q11 _
     (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 7 _ 21 rfl rfl) q9 _ (@Tropic.spot_intro q4 q11 9 q9 21 rfl rfl) (@Tropic.Op.subRow q4 q9 _)))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 21 rfl rfl) q8 _ (@Tropic.spot_intro q4 q11 6 q8 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 4 q6 21 rfl rfl)
     (@Tropic.Op.subRow q4 q6 q8)) _ q16
   have q18 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
   have q19 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q8)
   have q20 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q11 6 q8 21 rfl rfl) q19
   have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q20
   let q23 := Tropic.Step.two q4
   have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q8)
   have q71 : (∀ (q25 : Obj.El (IPred I)), ∀ q26 ∉ q25, AlmostLE (Scale.v g) (Scale.R.val (μ (plus q26 q25))) (Scale.R.val (μ q25) + Scale.R.val (f q26))) := fun (q25 : Obj.El (IPred I)) (q26 : Obj.El I) (q27 : q26 ∉ q25) =>
     let q29 := (Scale.R.val (μ (plus q26 q25)) - (Scale.R.val (μ q25) + Scale.R.val (f q26)) :); let q30 := (max q29 0 :); let q31 := (Tropic.Op.sub q4 q30 q8 :);
     let q32 : (Tropic.Basis q4) := (({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q30 q29) (Tropic.fork q4 1 (fun h => q29) fun h => q30)) (Tropic.fork q4 3 (fun h => q31) (Tropic.fork q4 4 (fun h =>
     q8) fun h => q10)) } : (Tropic.Basis q4)) :); have q33 := (Tropic.spot_intro q4 q32 0 (Tropic.Op.sub q4 q30 q29) 11 rfl rfl :); have q34 := (Tropic.Lin.radd _ _ _ _ q33 _ _ (Tropic.spot_intro q4 q32 1 q29 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q32 2 q30 11 rfl rfl) (Tropic.Op.subRow q4 q30 q29) :); have q35 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q32 3 q31 11 rfl rfl) _ _ (Tropic.spot_intro q4 q32 4 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q32 2 q30 11 rfl rfl) (Tropic.Op.subRow q4 q30 q8) :); have q36 := (Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzNeg _ _ _ q35) :); have q38 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _
     (Tropic.spot_intro q4 q32 4 q8 11 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q36) (Tropic.Pack.spot (Nat.pow 11 4)) q38 :); have q41 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q29)
     (@Iff.refl _) (h _ _ q27) :); have q46 := (Tropic.Lin.ofGood _ _ false q30 false _ _ (Tropic.spot_intro q4 q32 4 q8 11 rfl rfl) rfl :); have q50 := (Tropic.checked q4 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
     (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl :); have q70 := (fun (q28 : ¬AlmostLE (Scale.v g) (Scale.R.val (μ (plus q26 q25))) (Scale.R.val (μ q25) + Scale.R.val (f q26))) =>
     have q44 := (fun (q43 : ¬Tropic.Cmp q4 (Scale.v g) q10 q30) => q28 (@Iff.mpr _ _ (@Iff.refl _) q43) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q41) :); have q52 := (fun
     (q42 : ¬Tropic.Cmp q4 q23 q30 q31) => have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q32 3 q31 11 rfl rfl) q42 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q46
     (Tropic.Pack.spot (Nat.pow 11 3)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q32 _ q30 _ (Tropic.Lin.rzNeg _ _ _ q35)) _ q48 :); (Tropic.Lin.finish q4 q32 false q30 false (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.spot_intro q4 q32 2 q30 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q49 0 q50 q45 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q45 :);
     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q32 5 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q32 2 q30 11 rfl rfl) (Classical.byContradiction q44) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.rootMark q4
     (Scale.v g)) :); have q58 := (fun (q40 : Tropic.Promo q4 true q31 q29) => have q54 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40) q53 :); have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q4 q32 _ _
     (@Tropic.Mag.weak q4 q32 _ q23 q30 _ (Tropic.spot_intro q4 q32 2 q30 11 rfl rfl) q31 _ (Tropic.spot_intro q4 q32 3 q31 11 rfl rfl) (Classical.byContradiction q52) q45 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q32 _ q23 q31 _
     (Tropic.spot_intro q4 q32 3 q31 11 rfl rfl) q29 _ (Tropic.spot_intro q4 q32 1 q29 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) q53 (@Tropic.Mag.twoMark q4 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q32 1 q29 11 rfl rfl) _ _ (Tropic.spot_intro q4 q32 5 q10 11 rfl rfl) q41 q54 _ q56 (@Tropic.checked q4 q32 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q32 1 q29 11 rfl rfl) q58 :); have q62 := (fun (q60 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q30 q29)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q45
     (Tropic.Op.maxComp q4 q29 q8 q60) :); have q63 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q59 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q33 q63) :); have q68 := (fun (q65 : Tropic.Good q4 true true q31) => have q66 := (Tropic.Step.sign_zero _ q31 (Tropic.Op.maxY q4 q29 q8) q65 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q45 q66 :) :); (Tropic.Lin.finish q4 q32 true q31 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q64) 0 (@Tropic.checked q4 q32 _ 11 rfl rfl) q68 :) :); (Classical.byContradiction q70 :)
   have q74 := @ipred_le_sum_thru _ _ _ qi1 hg qi2 _ _ q71 (fun (q72 : Probe) => hμ q72) (fun (q73 : Probe) => hf q73)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q6) (@Iff.refl _) q74
   have q128 : (∀ (q78 : Obj.El (IPred I)), ∀ q79 ∉ q78, AlmostLE (Scale.v g) (Scale.R.val (μ q78) + Scale.R.val (f q79)) (Scale.R.val (μ (plus q79 q78)))) := fun (q78 : Obj.El (IPred I)) (q79 : Obj.El I) (q80 : q79 ∉ q78) =>
     let q82 := (Scale.R.val (μ q78) + Scale.R.val (f q79) :); have q83 := (Tropic.Op.subRow q4 q82 (Scale.R.val (μ (plus q79 q78))) :); let q84 := (q82 - Scale.R.val (μ (plus q79 q78)) :); let q85 := (max q84 0 :);
     let q86 := (Tropic.Op.sub q4 q85 q8 :); let q87 := (Scale.R.val (μ (plus q79 q78)) - q82 :);
     let q88 : (Tropic.Basis q4) := (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q84) fun h => Scale.R.val (μ (plus q79 q78))) (Tropic.fork q4 2 (fun h => q82) fun h => Tropic.Op.sub q4 q85 q84))
                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q85) fun h => q86) (Tropic.fork q4 6 (fun h => q8) (Tropic.fork q4 7 (fun h => q87) fun h => q10))) } : (Tropic.Basis q4)) :);
     have q89 := (Tropic.spot_intro q4 q88 1 (Scale.R.val (μ (plus q79 q78))) 17 rfl rfl :); have q90 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q88 0 q84 17 rfl rfl) _ _ q89 _ _ (Tropic.spot_intro q4 q88 2 q82 17 rfl rfl) q83 :);
     have q91 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q88 3 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q88 0 q84 17 rfl rfl) _ _ (Tropic.spot_intro q4 q88 4 q85 17 rfl rfl) (Tropic.Op.subRow q4 q85 q84) :);
     have q92 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q90) _ q91 :); have q93 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q88 _ (@Tropic.Lin.radd q4 q88 q86 _ (@Tropic.spot_intro q4 q88 5 q86 17 rfl rfl) q8 _
     (@Tropic.spot_intro q4 q88 6 q8 17 (@Eq.refl (Hy ℝ) q8) rfl) q85 _ (Tropic.spot_intro q4 q88 4 q85 17 rfl rfl) (@Tropic.Op.subRow q4 q85 q8))) _ (@Tropic.Lin.rzNeg q4 q88 _ (@Tropic.Lin.radd q4 q88 q87 _
     (@Tropic.spot_intro q4 q88 7 q87 17 rfl rfl) q82 _ (Tropic.spot_intro q4 q88 2 q82 17 rfl rfl) _ _ q89 (@Tropic.Op.subRow q4 _ q82))) :); have q94 := (Tropic.Lin.ofZero _ _ true q86 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q93) :);
     have q95 := (Tropic.Lin.ofGood _ _ _ q86 _ _ _ (Tropic.spot_intro q4 q88 6 q8 17 rfl rfl) q37 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot (Nat.pow 17 6)) q95 :); have q99 := (Tropic.Lin.ofZero _ _ false q85 _
     (@Tropic.Lin.rzNeg q4 q88 _ (@Tropic.Lin.radd q4 q88 q86 _ (@Tropic.spot_intro q4 q88 5 q86 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q88 6 q8 17 rfl rfl) q85 _ (Tropic.spot_intro q4 q88 4 q85 17 rfl rfl)
     (@Tropic.Op.subRow q4 q85 q8))) :); have q100 := (Tropic.Lin.ofGood _ _ false q85 false _ _ (Tropic.spot_intro q4 q88 6 q8 17 rfl rfl) rfl :); have q105 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q87) (@Iff.refl _) (h _ _ q80) :);
     have q127 := (fun (q81 : ¬AlmostLE (Scale.v g) q82 (Scale.R.val (μ (plus q79 q78)))) => have q104 := (fun (q103 : ¬Tropic.Cmp q4 (Scale.v g) q10 q85) => q81 (@Iff.mpr _ _ (@Iff.refl _) q103) :);
     have q106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q105) :); have q108 := (fun (q98 : ¬Tropic.Cmp q4 q23 q85 q86) => have q101 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q88 5 q86 17 rfl rfl) q98 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 6)) q100 (Tropic.Pack.spot (Nat.pow 17 5)) q101 :); (Tropic.Lin.finish q4 q88 false q85 false (Tropic.Pack.spot
     (Nat.pow 17 4)) (Tropic.spot_intro q4 q88 4 q85 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q102) 0 (@Tropic.checked q4 q88 _ 17 rfl rfl) q106 :) :); have q110 := (fun
     (q97 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q85 q84)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q106 (Tropic.Op.maxComp q4 q84 q8 q97) :); have q111 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q110) :); have q112 := (Tropic.Lin.ofGood _ _ _ q86 _ _ _ (@Tropic.spot_intro q4 q88 3 _ 17 rfl rfl) q111 :); have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q106 :);
     have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q88 8 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q88 4 q85 17 rfl rfl) (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.rootMark q4
     (Scale.v g)) :); have q119 := (fun (q113 : Tropic.Promo q4 false q86 q87) => have q115 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q113) q114 :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _
     (@Tropic.Mag.plus q4 q88 _ _ (@Tropic.Mag.weak q4 q88 _ q23 q85 _ (Tropic.spot_intro q4 q88 4 q85 17 rfl rfl) q86 _ (Tropic.spot_intro q4 q88 5 q86 17 rfl rfl) (Classical.byContradiction q108) q106 (@Tropic.Mag.twoMark q4 _)) _
     (@Tropic.Mag.weak q4 q88 _ q23 q86 _ (Tropic.spot_intro q4 q88 5 q86 17 rfl rfl) q87 _ (Tropic.spot_intro q4 q88 7 q87 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q113) q114 (@Tropic.Mag.twoMark q4 _))) :);
     have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q88 7 q87 17 rfl rfl) _ _ (Tropic.spot_intro q4 q88 8 q10 17 rfl rfl) q105 q115 _ q117 (@Tropic.checked q4 q88 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :);
     have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q88 7 q87 17 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q112 (Tropic.Pack.spot
     (Nat.pow 17 7)) q120 :); have q125 := (fun (q122 : Tropic.Good q4 true true q86) => have q123 := (Tropic.Step.sign_zero _ q86 (Tropic.Op.maxY q4 q84 q8) q122 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q108) q106 q123 :) :); (Tropic.Lin.finish q4 q88 true q86 true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro q4 _ 5 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q121) 0
     (@Tropic.checked q4 q88 _ 17 rfl rfl) q125 :) :); (Classical.byContradiction q127 :)
   have q129 := @ipred_ge_sum_thru _ _ _ qi1 hg qi2 _ _ q128 (fun (q72 : Probe) => hμ q72) (fun (q73 : Probe) => hf q73)
   have q130 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q10 q9) (@Iff.refl _) q129
   have q150 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q11 8 _ 21 rfl rfl) (@Tropic.Op.maxX q4 _ q8)
   have q158 := fun (q1 : ¬AlmostEq (Scale.v g) (Scale.R.val (μ fullP)) q2) => have q77 := (fun (q76 : ¬Tropic.Cmp q4 (Scale.v g) q10 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q76) :); have q131 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q77) (Tropic.Step.cmp_z _ _ _ _ q130) :); have q133 := (fun (q24 : Tropic.Cmp q4 q23 q5 q6) => have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q6 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 10 q10 21 rfl rfl) q75 (Tropic.Step.cmp_link _ _ _ _ q24 q131) _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ _ q10 _ (Tropic.spot_intro q4 q11 10 q10 21 rfl rfl) q5 _
     (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) (Classical.byContradiction q77) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.rootMark q4 (Scale.v g))) _ (@Tropic.Mag.weak q4 q11 _ q23 q5 _ (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) q6 _
     (Tropic.spot_intro q4 q11 4 q6 21 rfl rfl) q24 q131 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q11 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :) :); have q134 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q11 4 q6 21 rfl rfl) q133 :); have q139 := (fun (q22 : ¬Tropic.Cmp q4 q23 q5 q7) => have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 3 q7 21 rfl rfl) q22 :);
     have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q134 (Tropic.Pack.spot (Nat.pow 21 3)) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q5 _
     (Tropic.Lin.rzNeg _ _ _ q14)) _ q136 :); (Tropic.Lin.finish q4 q11 false q5 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.spot
     (Nat.pow 21 3)))) q137 0 (@Tropic.checked q4 q11 _ 21 rfl rfl) q131 :) :); have q140 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) q131 :); have q141 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q6 q8) true
     (Tropic.Op.maxComp q4 q5 q8 q140) :); have q142 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q11 5 _ 21 rfl rfl) q141 :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 10 q10 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) (Classical.byContradiction q77) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q148 := (fun (q143 : Tropic.Promo q4 true q7 q9) =>
     have q144 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) q140 :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q23 q5 _
     (Tropic.spot_intro q4 q11 0 q5 21 rfl rfl) q7 _ (Tropic.spot_intro q4 q11 3 q7 21 rfl rfl) (Classical.byContradiction q139) q131 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q23 q7 _
     (Tropic.spot_intro q4 q11 3 q7 21 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 9 q9 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q143) q140 (@Tropic.Mag.twoMark q4 _))) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 9 q9 21 rfl rfl) _ _ (Tropic.spot_intro q4 q11 10 q10 21 rfl rfl) q130 q144 _ q146 (@Tropic.checked q4 q11 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 9 q9 21 rfl rfl) q148 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q149 (Tropic.Pack.spot (Nat.pow 21 8)) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q142 _ q151 :); have q156 := (fun (q153 : Tropic.Good q4 true true q7) => have q154 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q4 q5 q8) q153 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q139) q131 q154 :) :); (Tropic.Lin.finish q4 q11 true q7 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
                                                          (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q152) 0 (@Tropic.checked q4 q11 _ 21 rfl rfl) q156 :)
   exact Classical.byContradiction q158)

theorem ipred_le_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) ≤ μ s + f i)
    (hμ : Legal μ) (hf : Legal f) :
    μ fullP ≤ μ emptyP + Scale.sum f := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := μ emptyP + Scale.sum f
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (μ fullP)
   let q6 := Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f)
   let q7 := Tropic.Op.sub q4 q5 q6
   let q8 := max (q5 - q6) 0
   let q9 := Tropic.Step.one q4
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) 0 (Tropic.Op.sub q4 q8 q7) 7 rfl rfl
   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) 1 q7 7 rfl rfl
   have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) 2 q8 7 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 q8 q7)
   have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q16 := @le_refl Scale instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder G
   have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
   let q39 := Tropic.Step.two q4
   have q44 := fun (q42 : Tropic.Good q4 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q42)
   have q64 : (∀ (q17 : Obj.El (IPred I)), ∀ q18 ∉ q17, AlmostLE (Scale.v G) (Scale.R.val (μ (plus q18 q17))) (Scale.R.val (μ q17) + Scale.R.val (f q18))) := fun (q17 : Obj.El (IPred I)) (q18 : Obj.El I) (q19 : q18 ∉ q17) =>
     let q21 := (Scale.R.val (μ (plus q18 q17)) :); let q22 := (Scale.R.val (μ q17) + Scale.R.val (f q18) :); let q23 := (q21 - q22 :); let q24 := (max q23 0 :); let q25 := (Tropic.Op.sub q4 q24 (Tropic.Step.zero q4) :);
     let q26 : (Tropic.Basis q4) := (({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q24 q23) fun h => q23) (Tropic.fork q4 2 (fun h => q24) (Tropic.fork q4 3 (fun h => q25) fun h =>
     Tropic.Step.zero q4)) } : (Tropic.Basis q4)) :); have q27 := (Tropic.spot_intro q4 q26 0 (Tropic.Op.sub q4 q24 q23) 11 rfl rfl :); have q28 := (Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q4 q26 1 q23 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q26 2 q24 11 rfl rfl) (Tropic.Op.subRow q4 q24 q23) :); have q29 := (Tropic.spot_intro q4 q26 4 (Tropic.Step.zero q4) 11 rfl rfl :); have q30 := (Tropic.Lin.radd _ _ _ _
     (Tropic.spot_intro q4 q26 3 q25 11 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro q4 q26 2 q24 11 rfl rfl) (Tropic.Op.subRow q4 q24 (Tropic.Step.zero q4)) :); have q31 := (Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q30) :);
     have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q31) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q29 q32) :); have q34 := (Iff.mp (@RTrop.le G (μ (plus q18 q17)) (μ q17 + f q18))
     (h _ _ q19) :); have q35 := (@Iff.mp (q21 ≤ Scale.R.val (μ q17 + f q18)) (Tropic.Good q4 true true q23) (Tropic.Op.leSub q4 q21 q22) q34 :); have q36 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
     (Tropic.spot_intro q4 q26 1 q23 11 rfl rfl) q35 :); have q46 := (Tropic.Lin.ofGood _ _ false q24 false _ _ q29 rfl :); have q50 := (Tropic.checked q4 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))))
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl :); have q63 := (fun (q20 : ¬AlmostLE (Scale.v G) q21 q22) => have q41 := (fun (q40 : ¬Tropic.Cmp q4 (Scale.v G) q9 q24) => q20 (@Iff.mpr _ _
     (@Iff.refl _) q40) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 :); have q52 := (fun (q38 : ¬Tropic.Cmp q4 q39 q24 q25) => have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q26 3 q25 11 rfl rfl) q38 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q46 (Tropic.Pack.spot (Nat.pow 11 3)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q4 q26 _ q24 _ (Tropic.Lin.rzNeg _ _ _ q30)) _ q48 :); (Tropic.Lin.finish q4 q26 false q24 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q26 2 q24 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
     (Nat.pow 11 3)))) q49 0 q50 q45 :) :); have q55 := (fun (q37 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q24 q23)) => have q53 := (Tropic.Op.maxComp q4 q23 (Tropic.Step.zero q4) q37 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q52) q45 q53 :) :); have q56 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q36
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q27 q56) :); have q61 := (fun (q58 : Tropic.Good q4 true true q25) => have q59 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q4 q23
     (Tropic.Step.zero q4)) q58 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q45 q59 :) :); (Tropic.Lin.finish q4 q26 true q25 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q57) 0 (@Tropic.checked q4 q26 _ 11 rfl rfl) q61 :) :); (Classical.byContradiction q63 :)
   have q67 := @ipred_le_sum_thru _ _ _ qi1 q16 qi1 _ _ q64 (fun (q65 : Probe) => hμ q65) (fun (q66 : Probe) => hf q66)
   have q68 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q8) (@Iff.refl _) q67
   let q70 := Scale.R.val q2
   have q86 := Tropic.Lin.ofGood _ _ true q7 false _ _ q10 (Tropic.Op.maxX q4 q7 (Tropic.Step.zero q4))
   have q92 := fun (q1 : ¬μ fullP ≤ q2) => have q72 := (fun (q69 : Tropic.Good q4 false false q7) => have q71 := (@Iff.mpr (q5 ≤ q70) (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) (Tropic.Step.of_zero _ _ true q69) :); (q1
     (Iff.mpr (@RTrop.le G (μ fullP) q2) q71) :) :); have q78 := (fun (q75 : q5 = q70) => have q76 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 q6) q75) :); have q77 := (@Iff.mpr (q5 ≤ q70)
     (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) q76 :); (q1 (Iff.mpr (@RTrop.le G (μ fullP) q2) q77) :) :); have q79 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (μ fullP) q2) (Iff.mpr (@Iff.refl _) q78) :); have q81 := (fun
     (q74 : ¬Tropic.Cmp q4 (Scale.v G) q9 q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q5 - q70)) (@Iff.refl _) q79 (@Iff.mpr _ _ (@Iff.refl _) q74) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) _ _ q11
     (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q85 := (fun (q15 : Tropic.Promo q4 true q7 q8) => have q73 := (Tropic.Step.cmp_link _ q39 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q15) q72 :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.weak q4 _ _ q39 q7 _ q11 q8 _ q12 (Tropic.Step.promo_cmp _ _ _ _ q15) q72 (@Tropic.Mag.twoMark q4 _)) :);
     have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) q68 q73 _ q83 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q85) (Tropic.Pack.spot (Nat.pow 7 0)) q86 :); have q90 := (fun (q88 : Tropic.Good q4 true true q7) => q1 (@Iff.mpr _ _ (@RTrop.le G (μ fullP) q2) (@Iff.mpr _ _
     (Tropic.Op.leSub q4 q5 q6) q88)) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) true q7 true
                                             (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                             (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                             (Tropic.Lin.plus _ _ _ _ _ q14 _ q87) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q90 :)
   exact Classical.byContradiction q92)

theorem ipred_ge_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ s + f i ≤ μ (plus i s))
    (hμ : Legal μ) (hf : Legal f) :
    μ emptyP + Scale.sum f ≤ μ fullP := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := μ emptyP + Scale.sum f
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f)
   let q6 := Scale.R.val (μ fullP)
   let q7 := Tropic.Op.sub q4 q5 q6
   let q8 := max (q5 - q6) 0
   let q9 := Tropic.Step.one q4
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) 0 (Tropic.Op.sub q4 q8 q7) 7 rfl rfl
   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) 1 q7 7 rfl rfl
   have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) 2 q8 7 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 q8 q7)
   have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q16 := @le_refl Scale instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder G
   have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
   let q39 := Tropic.Step.two q4
   have q44 := fun (q42 : Tropic.Good q4 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q42)
   have q64 : (∀ (q17 : Obj.El (IPred I)), ∀ q18 ∉ q17, AlmostLE (Scale.v G) (Scale.R.val (μ q17) + Scale.R.val (f q18)) (Scale.R.val (μ (plus q18 q17)))) := fun (q17 : Obj.El (IPred I)) (q18 : Obj.El I) (q19 : q18 ∉ q17) =>
     let q21 := (Scale.R.val (μ q17) + Scale.R.val (f q18) :); let q22 := (Scale.R.val (μ (plus q18 q17)) :); let q23 := (q21 - q22 :); let q24 := (max q23 0 :); let q25 := (Tropic.Op.sub q4 q24 (Tropic.Step.zero q4) :);
     let q26 : (Tropic.Basis q4) := (({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q24 q23) fun h => q23) (Tropic.fork q4 2 (fun h => q24) (Tropic.fork q4 3 (fun h => q25) fun h =>
     Tropic.Step.zero q4)) } : (Tropic.Basis q4)) :); have q27 := (Tropic.spot_intro q4 q26 0 (Tropic.Op.sub q4 q24 q23) 11 rfl rfl :); have q28 := (Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q4 q26 1 q23 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q26 2 q24 11 rfl rfl) (Tropic.Op.subRow q4 q24 q23) :); have q29 := (Tropic.spot_intro q4 q26 4 (Tropic.Step.zero q4) 11 rfl rfl :); have q30 := (Tropic.Lin.radd _ _ _ _
     (Tropic.spot_intro q4 q26 3 q25 11 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro q4 q26 2 q24 11 rfl rfl) (Tropic.Op.subRow q4 q24 (Tropic.Step.zero q4)) :); have q31 := (Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q30) :);
     have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q31) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q29 q32) :); have q34 := (Iff.mp (@RTrop.le G (μ q17 + f q18) (μ (plus q18 q17)))
     (h _ _ q19) :); have q35 := (@Iff.mp (Scale.R.val (μ q17 + f q18) ≤ q22) (Tropic.Good q4 true true q23) (Tropic.Op.leSub q4 q21 q22) q34 :); have q36 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
     (Tropic.spot_intro q4 q26 1 q23 11 rfl rfl) q35 :); have q46 := (Tropic.Lin.ofGood _ _ false q24 false _ _ q29 rfl :); have q50 := (Tropic.checked q4 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))))
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl :); have q63 := (fun (q20 : ¬AlmostLE (Scale.v G) q21 q22) => have q41 := (fun (q40 : ¬Tropic.Cmp q4 (Scale.v G) q9 q24) => q20 (@Iff.mpr _ _
     (@Iff.refl _) q40) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 :); have q52 := (fun (q38 : ¬Tropic.Cmp q4 q39 q24 q25) => have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q26 3 q25 11 rfl rfl) q38 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q46 (Tropic.Pack.spot (Nat.pow 11 3)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q4 q26 _ q24 _ (Tropic.Lin.rzNeg _ _ _ q30)) _ q48 :); (Tropic.Lin.finish q4 q26 false q24 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q26 2 q24 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
     (Nat.pow 11 3)))) q49 0 q50 q45 :) :); have q55 := (fun (q37 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q24 q23)) => have q53 := (Tropic.Op.maxComp q4 q23 (Tropic.Step.zero q4) q37 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q52) q45 q53 :) :); have q56 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q36
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q27 q56) :); have q61 := (fun (q58 : Tropic.Good q4 true true q25) => have q59 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q4 q23
     (Tropic.Step.zero q4)) q58 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q45 q59 :) :); (Tropic.Lin.finish q4 q26 true q25 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q57) 0 (@Tropic.checked q4 q26 _ 11 rfl rfl) q61 :) :); (Classical.byContradiction q63 :)
   have q67 := @ipred_ge_sum_thru _ _ _ qi1 q16 qi1 _ _ q64 (fun (q65 : Probe) => hμ q65) (fun (q66 : Probe) => hf q66)
   have q68 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q8) (@Iff.refl _) q67
   let q70 := Scale.R.val q2
   have q86 := Tropic.Lin.ofGood _ _ true q7 false _ _ q10 (Tropic.Op.maxX q4 q7 (Tropic.Step.zero q4))
   have q92 := fun (q1 : ¬q2 ≤ μ fullP) => have q72 := (fun (q69 : Tropic.Good q4 false false q7) => have q71 := (@Iff.mpr (q70 ≤ q6) (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) (Tropic.Step.of_zero _ _ true q69) :); (q1
     (Iff.mpr (@RTrop.le G q2 (μ fullP)) q71) :) :); have q78 := (fun (q75 : q70 = q6) => have q76 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 q6) q75) :); have q77 := (@Iff.mpr (q70 ≤ q6)
     (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) q76 :); (q1 (Iff.mpr (@RTrop.le G q2 (μ fullP)) q77) :) :); have q79 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 (μ fullP)) (Iff.mpr (@Iff.refl _) q78) :); have q81 := (fun
     (q74 : ¬Tropic.Cmp q4 (Scale.v G) q9 q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q70 - q6)) (@Iff.refl _) q79 (@Iff.mpr _ _ (@Iff.refl _) q74) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) _ _ q11
     (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q85 := (fun (q15 : Tropic.Promo q4 true q7 q8) => have q73 := (Tropic.Step.cmp_link _ q39 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q15) q72 :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.weak q4 _ _ q39 q7 _ q11 q8 _ q12 (Tropic.Step.promo_cmp _ _ _ _ q15) q72 (@Tropic.Mag.twoMark q4 _)) :);
     have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) q68 q73 _ q83 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q85) (Tropic.Pack.spot (Nat.pow 7 0)) q86 :); have q90 := (fun (q88 : Tropic.Good q4 true true q7) => q1 (@Iff.mpr _ _ (@RTrop.le G q2 (μ fullP)) (@Iff.mpr _ _
     (Tropic.Op.leSub q4 q5 q6) q88)) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q8 q7) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q9) }) true q7 true
                                             (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                             (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                             (Tropic.Lin.plus _ _ _ _ _ q14 _ q87) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q90 :)
   exact Classical.byContradiction q92)

theorem ipred_eq_sum
    (μ : IPred I → G.R) (f : I → G.R)
    (h : ∀ s i, i ∉ s → μ (plus i s) = μ s + f i)
    (hμ : Legal μ) (hf : Legal f) :
    μ fullP = μ emptyP + Scale.sum f := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := μ emptyP + Scale.sum f
   have q6 := @le_refl Scale instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder G
   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
   let q16 := Tropic.Step.one q15
   have q26 : (∀ (q7 : Obj.El (IPred I)), ∀ q8 ∉ q7, AlmostEq (Scale.v G) (Scale.R.val (μ (plus q8 q7))) (Scale.R.val (μ q7) + Scale.R.val (f q8))) := fun (q7 : Obj.El (IPred I)) (q8 : Obj.El I) (q9 : q8 ∉ q7) => let q11 := (Scale.R.val (μ
     (plus q8 q7)) :); let q12 := (Scale.R.val (μ q7) + Scale.R.val (f q8) :); let q18 := (q11 - q12 :); have q20 := (Iff.mp (@RTrop.eq G (μ (plus q8 q7)) (μ q7 + f q8)) (h _ _ q9) :); have q21 := (@Iff.mp (q11 = Scale.R.val (μ q7 + f q8))
     (Tropic.Good q15 false false q18) (Tropic.Op.eqSub q15 q11 q12) q20 :); have q25 := (fun (q10 : ¬AlmostEq (Scale.v G) q11 q12) => have q19 := (fun (q17 : ¬Tropic.Cmp q15 (Scale.v G) q16 q18) => q10 (@Iff.mpr _ _ (@Iff.refl _) q17) :);
     have q23 := (fun (q13 : ¬Tropic.Good q15 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q13 q21 :); have q24 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q23) :);
     (Tropic.Step.pos_one _ q24 :) :); (Classical.byContradiction q25 :)
   have q29 := @ipred_eq_sum_thru _ _ _ qi1 q6 qi1 _ _ q26 (fun (q27 : Probe) => hμ q27) (fun (q28 : Probe) => hf q28)
   let q30 := Tropic.Op.sub q15 (Scale.R.val (μ fullP)) (Scale.R.val (μ emptyP) + Scale.R.val (Scale.sum f))
   have q31 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q16 q30) (@Iff.refl _) q29
   have q32 := Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val (μ fullP) - Scale.R.val q2))
   have q33 := @Iff.mpr _ (¬Tropic.Cmp q15 (Scale.v G) q16 q30) q32 q31
   have q35 := fun (q1 : ¬μ fullP = q2) => have q4 := (fun (q3 : Scale.R.val (μ fullP) = Scale.R.val q2) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q2) q3) :); have q5 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (μ fullP) q2) (Iff.mpr
     (@Iff.refl _) q4) :); (@Iff.mp _ (¬¬Grow (Scale.v G) 1 (Scale.R.val (μ fullP) - Scale.R.val q2)) (@Iff.refl _) q5 q33 :)
   exact Classical.byContradiction q35)

end OAI.NumberTheory.RankCircuits.NSA
