-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Damage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

/-- Price tag: pole upper bound through σ (and σ coarser than the
rebate scale). -/
def Budget (a : W.Bundle X X') (σ : Scale) (b : W.Bundle Y Y') (f : X ⟶ₕ Y) (c : ℝˢ) :=
  σ ≤ t.r ∧ a.pole b f ≤ₐ[σ.v] c

variable {a : W.Bundle X X'} {b : W.Bundle Y Y'} {d : W.Bundle Z Z'}
  {f : X ⟶ₕ Y} {c e : ℝˢ}

theorem Budget.pole (h : a.Budget σ b f c) : a.pole b f ≤ₐ[σ.v] c := h.2

theorem Budget.relax (h : a.Budget σ b f c) (k : c ≤ₐ[σ.v] e) : a.Budget σ b f e := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (Bundle.pole a b f)
   let q6 := q5 - e
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q4
   let q9 := Tropic.Op.sub q4 q7 q8
   let q10 := max (c - e) 0
   let q11 := Tropic.Step.one q4
   let q12 := Tropic.Op.sub q4 q7 q6
   let q13 := q5 - c
   let q14 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q11) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q9) fun h => q6)
                                      (Tropic.fork q4 5 (fun h => e) fun h => q5))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q12) fun h => q8) (Tropic.fork q4 9 (fun h => q13) fun h => c)) (Tropic.fork q4 12
     (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 (max q13 0) q13) fun h => max q13 0) (Tropic.fork q4 13 (fun h => c - e) fun h => Tropic.Op.sub q4 q10 (c - e)))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 7 q12 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 4 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q7 29 rfl rfl) (Tropic.Op.subRow q4 q7 q6)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 3 q9 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 8 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q7 29 rfl rfl) (Tropic.Op.subRow q4 q7 q8)
   have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 4 q6 29 rfl rfl) e _ (@Tropic.spot_intro q4 _ 5 e 29 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 6 q5 29 rfl rfl)
     (@Tropic.Op.subRow q4 q5 e))) _ q17
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 9 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 10 c 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 q5 29 rfl rfl) (Tropic.Op.subRow q4 q5 c)
   have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 11 _ 29 rfl rfl) q13 _ (Tropic.spot_intro q4 q14 9 q13 29 rfl rfl) _ _
     (@Tropic.spot_intro q4 q14 12 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ q13)))
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 13 (c - e) 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 5 e 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 10 c 29 rfl rfl) (Tropic.Op.subRow q4 c e)
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 14 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 13 (c - e) 29 rfl rfl) q10 _
     (@Tropic.spot_intro q4 q14 0 q10 29 rfl rfl) (@Tropic.Op.subRow q4 q10 _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
   have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
   have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q14 8 q8 29 rfl rfl) q24
   let q28 := Tropic.Step.two q4
   have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v σ) q11 q10) (@Iff.refl _) k
   have q34 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q4 q14 8 q8 29 rfl rfl) rfl
   have q38 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q53 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q4 q14 11 _ 29 rfl rfl) (Tropic.Op.maxX q4 q13 q8)
   have q56 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q4 q14 14 _ 29 rfl rfl) (Tropic.Op.maxX q4 (c - e) q8)
   have q68 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q70 := fun (q1 : ¬Budget a σ b f e) => have q31 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v σ) q11 q7) => q1 (@And.intro _ _ (@And.left _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q29)) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q40 := (fun (q27 : ¬Tropic.Cmp q4 q28 q7 q9) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 3 q9 29 rfl rfl) q27 :);
     have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q34 (Tropic.Pack.spot (Nat.pow 29 3)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q36 :);
     (Tropic.Lin.finish q4 q14 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q14 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q37 0 q38 q33 :) :); have q42 := (fun
     (q26 : ¬Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q33 (Tropic.Op.maxComp q4 q6 q8 q26) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :);
     have q44 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q14 7 q12 29 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q44 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q23) _ q45 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q7 29 rfl rfl)
     (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q4 (Scale.v σ)) :); have q51 := (fun (q47 : Tropic.Promo q4 true q9 (max q13 0)) => have q49 := (Tropic.Mag.plus _ _ _ _ q48 _
     (@Tropic.Mag.plus q4 q14 _ _ (@Tropic.Mag.weak q4 q14 _ q28 q7 _ (Tropic.spot_intro q4 q14 2 q7 29 rfl rfl) q9 _ (Tropic.spot_intro q4 q14 3 q9 29 rfl rfl) (Classical.byContradiction q40) q33 (@Tropic.Mag.twoMark q4 _)) _
     (@Tropic.Mag.weak q4 q14 _ q28 q9 _ (Tropic.spot_intro q4 q14 3 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 12 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q9 _ _ q47) (@Tropic.Step.cmp_link q4 q28 q7 q9
     (Classical.byContradiction q40) q33) (@Tropic.Mag.twoMark q4 _))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q14 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@And.right _ _ h)) (@Tropic.Step.cmp_link q4 q28 q9 _ (@Tropic.Step.promo_cmp q4 q9 _ _ q47) (@Tropic.Step.cmp_link q4 q28 q7 q9 (Classical.byContradiction q40) q33)) _ q49 (@Tropic.checked q4 q14 _ 29 rfl rfl) :);
     (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q14 12 _ 29 rfl rfl) q51 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q52
     (Tropic.Pack.spot (Nat.pow 29 11)) q53 :); have q62 := (fun (q59 : Tropic.Good q4 true true q9) => have q60 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q4 q6 q8) q59 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q33 q60 :) :); have q64 := (fun (q2 : ¬Tropic.Promo q4 true q9 q10) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q10 29 rfl rfl) q2 :);
     have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q55 (Tropic.Pack.spot (Nat.pow 29 14)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ q46 _ (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) :);
     (Tropic.Lin.finish q4 q14 true q9 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q4 _ 3 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
     (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot
     (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 14))))) q58 0
     (@Tropic.checked q4 q14 _ 29 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q33 :);
     have q67 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q4 q14 _ _ (@Tropic.Mag.weak q4 q14 _ q28 q7 _ (Tropic.spot_intro q4 q14 2 q7 29 rfl rfl) q9 _ (Tropic.spot_intro q4 q14 3 q9 29 rfl rfl) (Classical.byContradiction q40) q33
     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q14 _ q28 q9 _ (Tropic.spot_intro q4 q14 3 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q4 q14 0 q10 29 rfl rfl) q65 q66 (@Tropic.Mag.twoMark q4 _))) :);
     have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q10 29 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q11 29 rfl rfl) q32 (Tropic.Step.cmp_link _ q28 _ _ q65 q66) _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

set_option maxHeartbeats 4000000 in
theorem Budget.coarsen {τ : Scale} (h : a.Budget σ b f c) (k : τ ≤ σ) :
    a.Budget τ b f c := by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Tropic.Step.one q4
                            let q6 := max (Scale.R.val (Bundle.pole a b f) - c) 0
                            have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v σ) q5 q6) (@Iff.refl _) (@And.right _ _ h)
                            let q9 := Tropic.Step.cost q4 (Scale.v τ)
                            let q10 := Tropic.Step.cost q4 (Scale.v σ)
                            let q11 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v τ)) (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h =>
                              q10) fun h => Scale.v σ)) }
                            have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl)
                            have q13 := Tropic.Mag.ofUnit _ _ (Scale.v t.r) _ (Tropic.Mag.negUnit _ _ _ q12)
                            let q15 := Tropic.Step.two q4
                            have q18 := fun (q16 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q16)
                            have q31 := fun (q7 : ¬Tropic.Cmp q4 (Scale.v t.r) (Scale.v τ) q5) => have q23 := (fun (q14 : Tropic.Cmp q4 q15 q10 q5) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q10 7 rfl rfl) _ _
                              (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) q14 q18 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :); have q20 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q10 7 rfl rfl) _
                              (Tropic.Mag.plus _ _ _ _ q13 _ q19) (@Tropic.checked q4 q11 _ 7 rfl rfl) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 (Scale.v τ) 7 rfl rfl) _ _
                              (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) k (Tropic.Step.cmp_z _ _ _ _ q7) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2
                              (Scale.v τ) 7 rfl rfl) q7 (Tropic.Step.cmp_z _ _ _ _ q8) _ q21 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Step.cmp_link _ q15 _ _
                              (Tropic.Step.cost_ub _ _ q23) q18 :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 5 (Scale.v σ) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) (@And.left _ _ h) q24
                              (Tropic.Mag.rootMark q4 (Scale.v t.r)) :); have q26 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q4 q11 4 q10 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 (Scale.v σ) 7 rfl rfl)
                              (Tropic.Step.cost_ub _ _ q23) q18 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :); have q27 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _
                              (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) _ q27 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 (Scale.v τ) 7 rfl rfl) _ _
                              (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) k (Tropic.Step.cmp_z _ _ _ _ q7) q28 :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl) _ _
                              (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q7 (Tropic.Step.cmp_z _ _ _ _ q8) _ q29 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :)
                            have q35 := Tropic.Mag.ofUnit _ _ (Scale.v σ) _ (Tropic.Mag.negUnit _ _ _ q12)
                            have q39 := fun (q37 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                            have q51 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                            have q53 := fun (q1 : ¬Budget a τ b f c) => have q33 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v τ) q5 q6) => have q32 := (@And.intro (τ ≤ t.r) (AlmostLE (Scale.v τ) (Scale.R.val (Bundle.pole a b f)) c)
                              (Classical.byContradiction q31) (@Iff.mpr _ _ (@Iff.refl _) q2) :); (q1 q32 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q44 := (fun
                              (q36 : Tropic.Cmp q4 q15 q9 q5) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) q36 q39 (Tropic.Mag.twoMark q4
                              (Scale.v σ)) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q9 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q40) (@Tropic.checked q4 q11 _ 7 rfl rfl) :);
                              have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q6 7 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q8) q41 :);
                              have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) q8 q34 _ q42 (@Tropic.checked q4 q11 _ 7 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q4 q11 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (Scale.v τ) 7 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39
                              (Tropic.Mag.twoMark q4 (Scale.v σ)) :); have q46 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.cost_ub _ _ q44) q39 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2
                              (Scale.v τ) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) k q46 (Tropic.Mag.rootMark q4 (Scale.v σ)) :); have q48 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q45 _ q47) :);
                              have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q9 7 rfl rfl) _ q48 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q6 7 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q8) q49 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q4 q11 3 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 7 rfl rfl) q8 q34 _ q50 q51 :); (Tropic.Mag.finish _ _ q52 :)
                            exact Classical.byContradiction q53)

variable [C.Compact] [W.Graded]

theorem Arrow.budget {f'} (h : a.Arrow b f f') (hs : σ ≤ t.r) : a.Budget σ b f 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v t.h
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) q4 q5) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q7 := Tropic.Step.cost q3 (Scale.v σ)
   let q8 := Scale.R.val (Bundle.pole a b f) - 0
   let q9 := max q8 0
   let q10 := Tropic.Op.sub q3 q9 q8
   let q11 := Tropic.Step.zero q3
   let q12 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q5) (Tropic.fork q3 2 (fun h => Scale.v σ) (Tropic.fork q3 3 (fun h => q4) fun h => Tropic.Step.cost q3 q4)))
                                      (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => q8) fun h => q9) (Tropic.fork q3 7 (fun h => q10) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q9 q11) fun h => q11))) }
   have q13 := Tropic.spot_intro q3 q12 4 (Tropic.Step.cost q3 q4) 7 rfl rfl
   let q14 := Tropic.Mag.join q3 (Scale.v t.r) q4
   have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q14)
   let q16 := Tropic.Step.two q3
   have q17 := Tropic.Mag.weak q3 q12 q14 q16 q4 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q3 q12 3 q4 7 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 7 4)) q13 (Tropic.Step.cost_lb q3 q4)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 q14)
   have q18 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q15) _ q17
   have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q5 7 rfl rfl))) _ q18
   have q20 := @pole _ _ _ _ _ _ _ _ _ _ _ _ _ qi1 qi2 _ _ h (Roof.fast t)
   have q21 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q8) (@Iff.refl _) q20
   have q22 := Tropic.checked q3 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
   have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 3 q4 7 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q21) _ q19 q22
   have q25 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q10 _ (@Tropic.spot_intro q3 q12 7 q10 7 rfl rfl) q8 _ (Tropic.spot_intro q3 q12 5 q8 7 rfl rfl) q9 _
     (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl) (@Tropic.Op.subRow q3 q9 q8)))
   have q33 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 8 _ 7 rfl rfl) q11 _ (@Tropic.spot_intro q3 q12 9 q11 7 rfl rfl) q9 _
     (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl) (@Tropic.Op.subRow q3 q9 q11)))
   have q34 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q3 q12 9 q11 7 rfl rfl) rfl
   have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl)
   have q47 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q46)
   have q49 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q46)
   have q52 := fun (q50 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
   have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q14)
   have q69 := fun (q1 : ¬Budget a σ b f 0) => have q30 := (fun (q28 : ¬Tropic.Cmp q3 (Scale.v σ) q5 q9) => q1 (@And.intro _ _ hs (@Iff.mpr _ _ (@Iff.refl _) q28)) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q21) :); have q38 := (fun (q32 : ¬Tropic.Good q3 false false q10) => have q35 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (@Tropic.spot_intro q3 q12 8 _ 7 rfl rfl)
     (Tropic.Op.maxComp q3 q8 q11 q32) :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 9)) q34 (Tropic.Pack.spot (Nat.pow 7 8)) q35 :); (Tropic.Lin.finish q3 q12 false q9 false (Tropic.Pack.spot (Nat.pow 7 6))
     (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.Pack.spot (Nat.pow 7 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 6)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 9)) (Tropic.Pack.spot (Nat.pow 7 8)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q3 q12 _ 7 rfl rfl) q31 :) :); have q40 := (fun (q27 : Tropic.Cmp q3 q16 q9 q10) =>
     Tropic.Step.cmp_link _ _ _ _ q27 q31 (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q12 7 q10 7 rfl rfl) q40 :); have q44 := (fun (q24 : ¬Tropic.Cmp q3 q16 q9 q8) =>
     have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q12 5 q8 7 rfl rfl) q24 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 5)) q26 (Tropic.Pack.spot (Nat.pow 7 7)) q41 :);
     (Tropic.Lin.finish q3 q12 false q9 false (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 7))
     (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.spot (Nat.pow 7 7)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q42) 0
     (@Tropic.checked q3 q12 _ 7 rfl rfl) q31 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q31 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl) _ _
     (Tropic.spot_intro q3 q12 5 q8 7 rfl rfl) (Classical.byContradiction q44) q31 (Tropic.Mag.twoMark q3 q4) :); have q58 := (fun (q48 : Tropic.Cmp q3 q16 q7 q5) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q12 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl) q48 q52 (Tropic.Mag.twoMark q3 q4) :); have q54 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q7 7 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q49 _ q53) (@Tropic.checked q3 q12 _ 7 rfl rfl) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl)
     (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q21) q54 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 5 q8 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl) q21 q45 _
     (Tropic.Mag.plus _ _ _ _ q55 _ q56) (@Tropic.checked q3 q12 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_ub _ _ q58) q52 :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q12 2 (Scale.v σ) 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl) hs q59 q60 :); have q62 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q3 q12 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 2
     (Scale.v σ) 7 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q52 (Tropic.Mag.twoMark q3 q14) :); have q63 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q3 q12 0 q7 7 rfl rfl) _ q63 (@Tropic.checked q3 q12 _ 7 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl)
     (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q21) q64 :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 6 q9 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 5 q8 7 rfl rfl)
     (Classical.byContradiction q44) q31 (Tropic.Mag.twoMark q3 q14) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 5 q8 7 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q5 7 rfl rfl) q21 q45 _
     (Tropic.Mag.plus _ _ _ _ q65 _ q66) (@Tropic.checked q3 q12 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q67) :)
   exact Classical.byContradiction q69)

theorem Budget.comp {g : Y ⟶ₕ Z} (k : b.Budget σ d g e) (h : a.Budget σ b f c) :
    a.Budget σ d (g.comp f) (c + e) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v t.h
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) q4 q5) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q7 := Tropic.Step.cost q3 (Scale.v σ)
   let q8 := Scale.R.val (Bundle.pole a b f)
   let q9 := Scale.R.val (Bundle.pole b d g)
   let q10 := max (Scale.R.val (Bundle.pole a d (Hom.comp g f)) - (q8 + q9)) 0
   let q11 := Scale.R.val (Bundle.pole a d (Hom.comp g f)) - (c + e)
   let q12 := max q11 0
   let q13 := Tropic.Step.zero q3
   let q14 := Tropic.Op.sub q3 q12 q13
   let q15 := q8 - c
   let q16 := q9 - e
   let q17 : (Tropic.Basis q3) := { base := 43, env := Tropic.fork q3 12 (Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q5) fun h => Scale.v σ)) (Tropic.fork q3 3 (fun h => q4)
                                      (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q4) fun h => q10))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q12) (Tropic.fork q3 7 (fun h => q14) fun h => c)) (Tropic.fork q3 10 (Tropic.fork q3 9
                                      (fun h => e) fun h => c + e) (Tropic.fork q3 11 (fun h => q11) fun h => Scale.R.val (Bundle.pole a d (Hom.comp g f)))))) (Tropic.fork q3 18 (Tropic.fork q3 15 (Tropic.fork q3 13 (fun h =>
     Tropic.Op.sub q3 q12 q11) (Tropic.fork q3 14 (fun h => q13) fun h => q15)) (Tropic.fork q3 16 (fun h => q8) (Tropic.fork q3 17 (fun h => Tropic.Op.sub q3 (max q15 0) q15) fun h => max q15 0))) (Tropic.fork q3 21 (Tropic.fork q3 19
     (fun h => q16) (Tropic.fork q3 20 (fun h => q9) fun h => Tropic.Op.sub q3 (max q16 0) q16)) (Tropic.fork q3 23 (Tropic.fork q3 22 (fun h => max q16 0) fun h => q8 + q9) (Tropic.fork q3 24 (fun h => Scale.R.val (Bundle.pole a d
     (Hom.comp g f)) - (q8 + q9)) fun h => Tropic.Op.sub q3 q10 (Scale.R.val (Bundle.pole a d (Hom.comp g f)) - (q8 + q9)))))) }
   have q18 := Tropic.spot_intro q3 q17 4 (Tropic.Step.cost q3 q4) 43 rfl rfl
   let q19 := Tropic.Mag.join q3 (Scale.v t.r) q4
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q19)
   let q21 := Tropic.Step.two q3
   have q22 := Tropic.Mag.weak q3 q17 q19 q21 q4 (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q3 q17 3 q4 43 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 43 4)) q18 (Tropic.Step.cost_lb q3 q4)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 q19)
   have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q20) _ q22
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q5 43 rfl rfl))) _ q23
   have q25 := @pole_comp _ _ _ _ _ _ _ X Y Z X' Y' Z' a b d qi1 qi2 f g (Roof.fast t)
   have q26 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q10) (@Iff.refl _) q25
   have q27 := Tropic.checked q3 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
   have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 3 q4 43 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q26) _ q24 q27
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 c _ (@Tropic.spot_intro q3 q17 8 c 43 rfl rfl) e _ (@Tropic.spot_intro q3 q17 9 e 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q17 10 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 q11 _ (@Tropic.spot_intro q3 q17 11 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 10 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q17 12 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q17 15 q15 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 8 c 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 16 q8 43 rfl rfl) (Tropic.Op.subRow q3 q8 c)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q13 _ (@Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) q12 _
     (@Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (@Tropic.Op.subRow q3 q12 q13))) _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 13 _ 43 rfl rfl) q11 _ (@Tropic.spot_intro q3 q17 11 q11 43 rfl rfl) q12 _ (@Tropic.spot_intro q3 q17 6 q12 43 rfl rfl)
     (@Tropic.Op.subRow q3 q12 q11)) _ q32
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q17 19 q16 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 9 e 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 20 q9 43 rfl rfl) (Tropic.Op.subRow q3 q9 e)
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 21 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q3 q17 19 q16 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ q16)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 17 _ 43 rfl rfl) q15 _ (Tropic.spot_intro q3 q17 15 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl)
     (@Tropic.Op.subRow q3 _ q15))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 23 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 12 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _)) _
     (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 25 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 24 _ 43 rfl rfl) q10 _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) (@Tropic.Op.subRow q3 q10 _)))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q17 q8 _ (Tropic.spot_intro q3 q17 16 q8 43 rfl rfl) q9 _ (Tropic.spot_intro q3 q17 20 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 23 _ 43 rfl rfl) rfl) _ q37
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
   have q40 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q13)
   have q41 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) q40
   have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q39) (Tropic.Pack.spot (Nat.pow 43 14)) q41
   have q44 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q13 _ (Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) q12 _
     (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (@Tropic.Op.subRow q3 q12 q13)))
   have q45 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) rfl
   have q65 := Tropic.checked q3 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 1))) 43 rfl rfl
   have q79 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q3 q17 17 _ 43 rfl rfl) (Tropic.Op.maxX q3 q15 q13)
   have q82 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q3 q17 25 _ 43 rfl rfl) (@Tropic.Op.maxX q3 _ q13)
   have q84 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q3 q17 21 _ 43 rfl rfl) (Tropic.Op.maxX q3 q16 q13)
   have q96 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl)
   have q97 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q96)
   have q98 := Tropic.spot_intro q3 q17 2 (Scale.v σ) 43 rfl rfl
   have q100 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q96)
   have q103 := fun (q101 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q101)
   have q111 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q19)
   have q120 := fun (q1 : ¬Budget a σ d (Hom.comp g f) (c + e)) => have q50 := (fun (q48 : ¬Tropic.Cmp q3 (Scale.v σ) q5 q12) => q1 (@And.intro _ _ (@And.left _ _ k) (@Iff.mpr _ _ (@Iff.refl _) q48)) :);
     have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q53 := (fun (q43 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q12 q11)) =>
     have q46 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) (Tropic.Op.maxComp q3 q11 q13 q43) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q45 (Tropic.Pack.spot
     (Nat.pow 43 7)) q46 :); (Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 0
     (@Tropic.checked q3 q17 _ 43 rfl rfl) q51 :) :); have q54 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q53) :); have q55 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q3 q17 13 _ 43 rfl rfl) q54 :);
     have q59 := (fun (q57 : Tropic.Good q3 false false q14) => Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7))))
     (@Tropic.Lin.plus q3 q17 _ q12 _ q44 _ (@Tropic.Lin.plus q3 q17 _ q12 _ q45 _ (@Tropic.Lin.ofGood q3 q17 _ q12 _ q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q57))) 0 (@Tropic.checked q3 q17 _ 43 rfl rfl) q51 :);
     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q3
     (Scale.v σ)) :); have q67 := (fun (q62 : ¬Tropic.Cmp q3 q21 q12 q14) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 43 14)) q45 (Tropic.Pack.spot (Nat.pow 43 7)) q63 :); (Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
     (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q64) 0 q65 q51 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl)
     (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q3 (Scale.v σ)) :); have q71 := (fun (q56 : Tropic.Promo q3 true q14 (max q15 0)) => have q60 := (Tropic.Step.cmp_link _ q21 _ _ (@Tropic.Step.promo_cmp q3 q14 _ _ q56) q59 :);
     have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q17 _ q21 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q3 q14 _ _ q56) q59
     (@Tropic.Mag.twoMark q3 _)) _ q68 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q60 _
     (Tropic.Mag.plus _ _ _ _ q61 _ q69) (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl) q71 :);
     have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q72 :); have q77 := (fun (q74 : Tropic.Promo q3 true q14 (max q16 0)) =>
     have q75 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q3 q17 _ _ (@Tropic.Mag.weak q3 q17 _ q21 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl)
     (@Tropic.Step.promo_cmp q3 q14 _ _ q74) q59 (Tropic.Mag.twoMark q3 (Scale.v σ))) _ q68) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ k)) (@Tropic.Step.cmp_link q3 q21 q14 _ (@Tropic.Step.promo_cmp q3 q14 _ _ q74) q59) _ q75 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :);
     have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl) q77 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 17)) q79 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 22))) q78 :); have q92 := (fun (q87 : Tropic.Good q3 true true q14) => have q88 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q3 q11 q13) q87 :); have q89 := (Tropic.Lin.ofGood _ _ false q12 false _ _
     (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q45 (Tropic.Pack.spot (Nat.pow 43 7)) q89 :); (Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot
     (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q90) 0 q65 q51 :) :); have q94 := (fun
     (q29 : ¬Tropic.Promo q3 true q14 q10) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) q29 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q81
     (Tropic.Pack.spot (Nat.pow 43 25)) q82 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 21)) q84 _ q83 :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q42 _ q73) _
     (Tropic.Lin.plus _ _ _ _ _ q80 _ q85) :); (Tropic.Lin.finish q3 q17 true q14 true (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot
     (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
     (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))))))))
     (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.spot (Nat.pow 43 25)))))) q86 0
     (@Tropic.checked q3 q17 _ 43 rfl rfl) q92 :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q109 := (fun (q99 : Tropic.Cmp q3 q21 q7 q5) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) q99 q103 (Tropic.Mag.twoMark q3 q4) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q100 _ q104) (@Tropic.checked q3 q17 _ 43 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl)
     (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q3 q17 q4 _ (@Tropic.Mag.weak q3 q17 q4 q21 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q10 _
     (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) q95 q59 (Tropic.Mag.twoMark q3 q4)) _ (@Tropic.Mag.weak q3 q17 q4 q21 q12 _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl)
     (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q3 q4))) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) q26
     (Tropic.Step.cmp_link _ q21 _ _ q95 q59) _ q107 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.cost_ub _ _ q109) q103 :);
     have q112 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) (@And.left _ _ k) q110 q111 :); have q113 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _ _ q98
     (Tropic.Step.cost_ub _ _ q109) q103 (Tropic.Mag.twoMark q3 q19) :); have q114 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) :); have q115 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _ q114 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl)
     (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) q115 :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.plus q3 q17 q19 _ (@Tropic.Mag.weak q3 q17 q19 q21 q14 _
     (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q10 _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) q95 q59 (Tropic.Mag.twoMark q3 q19)) _ (@Tropic.Mag.weak q3 q17 q19 q21 q12 _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) q14 _
     (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q3 q19))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) _ _
     (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) q26 (Tropic.Step.cmp_link _ q21 _ _ q95 q59) _ q117 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q118) :)
   exact Classical.byContradiction q120)

theorem Budget.inverse (h : a.Budget σ b f c)
    (g : Y ⟶ₕ X) (hfg : f.comp g = Hom.id _) (hgf : g.comp f = Hom.id _) :
    b.Budget σ a g (c + (b.vol - (a.vol : ℝˢ))) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := c + (Scale.R.val (vol b) - Scale.R.val (vol a))
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.v t.h
   let q6 := Tropic.Step.one q4
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) q5 q6) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q8 := Tropic.Step.cost q4 (Scale.v σ)
   let q9 := Scale.R.val (Bundle.pole a b f)
   let q10 := q9 - Scale.R.val (vol a) - (Scale.R.val (Bundle.pole b a g) - Scale.R.val (vol b))
   let q11 := Scale.R.val (Bundle.pole b a g) - q2
   let q12 := max q11 0
   let q13 := Tropic.Step.zero q4
   let q14 := Tropic.Op.sub q4 q12 q13
   let q15 := q9 - c
   let q16 : (Tropic.Basis q4) := { base := 37, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q6) (Tropic.fork q4 2 (fun h => Scale.v σ) (Tropic.fork q4 3 (fun h => q5) fun h =>
                                      Tropic.Step.cost q4 q5))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q10) (Tropic.fork q4 6 (fun h => q12) fun h => q14)) (Tropic.fork q4 8 (fun h => Scale.R.val (vol b) - Scale.R.val (vol a))
                                      (Tropic.fork q4 9 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val (vol b))))) (Tropic.fork q4 16 (Tropic.fork q4 13 (Tropic.fork q4 11 (fun h => c) (Tropic.fork q4 12 (fun h => q2) fun h => q11))
     (Tropic.fork q4 14 (fun h => Scale.R.val (Bundle.pole b a g)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 q12 q11) fun h => q13))) (Tropic.fork q4 19 (Tropic.fork q4 17 (fun h => q15) (Tropic.fork q4 18 (fun h => q9) fun h =>
     Tropic.Op.sub q4 (max q15 0) q15)) (Tropic.fork q4 20 (fun h => max q15 0) (Tropic.fork q4 21 (fun h => q9 - Scale.R.val (vol a)) fun h => Scale.R.val (Bundle.pole b a g) - Scale.R.val (vol b))))) }
   have q17 := Tropic.spot_intro q4 q16 4 (Tropic.Step.cost q4 q5) 37 rfl rfl
   let q18 := Tropic.Mag.join q4 (Scale.v t.r) q5
   have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q18)
   let q20 := Tropic.Step.two q4
   have q21 := Tropic.Mag.weak q4 q16 q18 q20 q5 (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro q4 q16 3 q5 37 rfl rfl) (Tropic.Step.cost q4 q5) (Tropic.Pack.spot (Nat.pow 37 4)) q17 (Tropic.Step.cost_lb q4 q5)
     (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 q18)
   have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q19) _ q21
   have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q6 37 rfl rfl))) _ q22
   have q24 := @pole_inverse _ _ _ _ _ _ _ _ _ X' Y' a b qi1 qi2 _ _ hfg hgf (Roof.fast t)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q6 q10) (@Iff.refl _) q24
   have q26 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
   have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q5 37 rfl rfl) q7 (Tropic.Step.cmp_z _ _ _ _ q25) _ q23 q26
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 8 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 9 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 10 _ 37 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 c _ (@Tropic.spot_intro q4 q16 11 c 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 8 _ 37 rfl rfl) q2 _ (@Tropic.spot_intro q4 q16 12 q2 37 rfl rfl) rfl))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 15 _ 37 rfl rfl) q11 _ (@Tropic.spot_intro q4 q16 13 q11 37 rfl rfl) q12 _ (@Tropic.spot_intro q4 q16 6 q12 37 rfl rfl)
     (@Tropic.Op.subRow q4 q12 q11)) _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q14 _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) q13 _ (@Tropic.spot_intro q4 q16 16 q13 37 rfl rfl) q12 _
     (@Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (@Tropic.Op.subRow q4 q12 q13)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q11 _ (@Tropic.spot_intro q4 q16 13 q11 37 rfl rfl) q2 _ (@Tropic.spot_intro q4 q16 12 q2 37 rfl rfl) _ _
     (@Tropic.spot_intro q4 q16 14 _ 37 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ q30
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 17 q15 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 11 c 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 18 q9 37 rfl rfl) (Tropic.Op.subRow q4 q9 c)
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 19 _ 37 rfl rfl) q15 _ (Tropic.spot_intro q4 q16 17 q15 37 rfl rfl) _ _
     (@Tropic.spot_intro q4 q16 20 _ 37 rfl rfl) (@Tropic.Op.subRow q4 _ q15)))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 22 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 10 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 14 _ 37 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q10 _ (Tropic.spot_intro q4 q16 5 q10 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 22 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 21 _ 37 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 21 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 9 _ 37 rfl rfl) q9 _ (Tropic.spot_intro q4 q16 18 q9 37 rfl rfl)
     (@Tropic.Op.subRow q4 q9 _))) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q35)
   have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q13)
   have q38 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q16 16 q13 37 rfl rfl) q37
   have q40 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q14 _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 16 q13 37 rfl rfl) q12 _
     (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (@Tropic.Op.subRow q4 q12 q13)))
   have q41 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q4 q16 16 q13 37 rfl rfl) rfl
   have q63 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 6)) 1))) 37 rfl rfl
   have q72 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q4 q16 19 _ 37 rfl rfl) (Tropic.Op.maxX q4 q15 q13)
   have q84 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl)
   have q85 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q84)
   have q86 := Tropic.spot_intro q4 q16 2 (Scale.v σ) 37 rfl rfl
   have q88 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q84)
   have q91 := fun (q89 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q89)
   have q99 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q18)
   have q108 := fun (q1 : ¬Budget b σ a g q2) => have q46 := (fun (q44 : ¬Tropic.Cmp q4 (Scale.v σ) q6 q12) => q1 (@And.intro _ _ (@And.left _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q44)) :); have q47 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q49 := (fun (q39 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q12 q11)) => have q42 := (Tropic.Lin.ofGood _ _ false q12 false _ _
     (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) (Tropic.Op.maxComp q4 q11 q13 q39) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q41 (Tropic.Pack.spot (Nat.pow 37 7)) q42 :);
     (Tropic.Lin.finish q4 q16 false q12 false (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
     (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0
     (@Tropic.checked q4 q16 _ 37 rfl rfl) q47 :) :); have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q16 15 _ 37 rfl rfl) q50 :);
     have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q36) _ q52 :);
     have q57 := (fun (q55 : Tropic.Good q4 false false q14) => Tropic.Lin.finish q4 q16 false q12 false (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 7))))
     (@Tropic.Lin.plus q4 q16 _ q12 _ q40 _ (@Tropic.Lin.plus q4 q16 _ q12 _ q41 _ (@Tropic.Lin.ofGood q4 q16 _ q12 _ q14 _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) q55))) 0 (@Tropic.checked q4 q16 _ 37 rfl rfl) q47 :);
     have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q4
     (Scale.v σ)) :); have q65 := (fun (q60 : ¬Tropic.Cmp q4 q20 q12 q14) => have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 37 16)) q41 (Tropic.Pack.spot (Nat.pow 37 7)) q61 :); (Tropic.Lin.finish q4 q16 false q12 false (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot
     (Nat.pow 37 7)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q62) 0 q63 q47 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl)
     (Classical.byContradiction q65) q47 (Tropic.Mag.twoMark q4 (Scale.v σ)) :); have q69 := (fun (q54 : Tropic.Promo q4 true q14 (max q15 0)) => have q58 := (Tropic.Step.cmp_link _ q20 _ _ (@Tropic.Step.promo_cmp q4 q14 _ _ q54) q57 :);
     have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q16 _ q20 q14 _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 20 _ 37 rfl rfl) (@Tropic.Step.promo_cmp q4 q14 _ _ q54) q57
     (@Tropic.Mag.twoMark q4 _)) _ q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 20 _ 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q58 _
     (Tropic.Mag.plus _ _ _ _ q59 _ q67) (@Tropic.checked q4 q16 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 20 _ 37 rfl rfl) q69 :); have q80 := (fun
     (q75 : Tropic.Good q4 true true q14) => have q76 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q4 q11 q13) q75 :); have q77 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) q76 :);
     have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) q41 (Tropic.Pack.spot (Nat.pow 37 7)) q77 :); (Tropic.Lin.finish q4 q16 false q12 false (Tropic.Pack.spot (Nat.pow 37 6))
     (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 7)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q78) 0 q63 q47 :) :); have q82 := (fun (q28 : ¬Tropic.Promo q4 false q14 q10) =>
     have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q10 37 rfl rfl) q28 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 19)) q72 (Tropic.Pack.spot (Nat.pow 37 5)) q71 :);
     have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))) q70 _ q73 :); (Tropic.Lin.finish q4 q16 true q14 true (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5))
     (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q74) 0 (@Tropic.checked q4 q16 _ 37 rfl rfl) q80 :) :);
     have q83 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82) :); have q97 := (fun (q87 : Tropic.Cmp q4 q20 q8 q6) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q8 37 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) q87 q91 (Tropic.Mag.twoMark q4 q5) :); have q93 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q8 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q88 _ q92)
     (@Tropic.checked q4 q16 _ 37 rfl rfl) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) (Classical.byContradiction q46)
     (Tropic.Step.cmp_z _ _ _ _ q25) q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ q94 _ (@Tropic.Mag.plus q4 q16 q5 _ (@Tropic.Mag.weak q4 q16 q5 q20 q14 _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) q10 _
     (Tropic.spot_intro q4 q16 5 q10 37 rfl rfl) q83 q57 (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q16 q5 q20 q12 _ (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) q14 _ (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl)
     (Classical.byContradiction q65) q47 (Tropic.Mag.twoMark q4 q5))) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q10 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) q25
     (Tropic.Step.cmp_link _ q20 _ _ q83 q57) _ q95 (@Tropic.checked q4 q16 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.cost_ub _ _ q97) q91 :);
     have q100 := (Tropic.Mag.weak _ _ _ _ _ _ q86 _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) (@And.left _ _ h) q98 q99 :); have q101 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q16 0 q8 37 rfl rfl) _ _ q86
     (Tropic.Step.cost_ub _ _ q97) q91 (Tropic.Mag.twoMark q4 q18) :); have q102 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q100 _ q101) :); have q103 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q4 q16 0 q8 37 rfl rfl) _ q102 (@Tropic.checked q4 q16 _ 37 rfl rfl) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl)
     (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q25) q103 :); have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q4 q16 q18 _ (@Tropic.Mag.weak q4 q16 q18 q20 q14 _
     (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) q10 _ (Tropic.spot_intro q4 q16 5 q10 37 rfl rfl) q83 q57 (Tropic.Mag.twoMark q4 q18)) _ (@Tropic.Mag.weak q4 q16 q18 q20 q12 _ (Tropic.spot_intro q4 q16 6 q12 37 rfl rfl) q14 _
     (Tropic.spot_intro q4 q16 7 q14 37 rfl rfl) (Classical.byContradiction q65) q47 (Tropic.Mag.twoMark q4 q18))) :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q10 37 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 1 q6 37 rfl rfl) q25 (Tropic.Step.cmp_link _ q20 _ _ q83 q57) _ q105 (@Tropic.checked q4 q16 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q106) :)
   exact Classical.byContradiction q108)

theorem Budget.reverse {Y' : HPrime → H.Obj} {b : W.Bundle X Y'}
    (h : a.Budget σ b (Hom.id _) c) :
    b.Budget σ a (Hom.id _) (c + (b.vol - (a.vol : ℝˢ))) :=
  h.inverse _ (Hom.comp_id _) (Hom.id_comp _)

theorem Budget.grade (h : a.Budget σ b f c) (U : X.Sub) (V : Y.Sub) :
    a.d U + (b.d V : ℝˢ) ≤ₐ[σ.v]
      a.d (f.stop U V) + (b.d (f.pass U V) : ℝˢ) + c := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a U) + Scale.R.val (d b V)
   let q3 := Scale.R.val (d a (Hom.stop f U V)) + Scale.R.val (d b (Hom.pass f U V))
   let q4 := q3 + c
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.v t.h
   let q8 := Tropic.Step.one q6
   have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) q7 q8) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q10 := Tropic.Step.cost q6 (Scale.v σ)
   let q11 := Scale.R.val (Bundle.pole a b f)
   let q12 := max (q2 - (q3 + q11)) 0
   let q13 := q2 - q4
   let q14 := max q13 0
   let q15 := Tropic.Step.zero q6
   let q16 := Tropic.Op.sub q6 q14 q15
   let q17 := q11 - c
   let q18 : (Tropic.Basis q6) := { base := 35, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => Scale.v σ) (Tropic.fork q6 3 (fun h => q7) fun h =>
                                      Tropic.Step.cost q6 q7))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q12) (Tropic.fork q6 6 (fun h => q14) fun h => q16)) (Tropic.fork q6 8 (fun h => q3) (Tropic.fork q6 9 (fun h => c) fun h =>
                                      q4)))) (Tropic.fork q6 15 (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q13) fun h => q2) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 q14 q13) (Tropic.fork q6 14 (fun h => q15) fun h => q17)))
     (Tropic.fork q6 18 (Tropic.fork q6 16 (fun h => q11) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 (max q17 0) q17) fun h => max q17 0)) (Tropic.fork q6 19 (fun h => q3 + q11) (Tropic.fork q6 20 (fun h => q2 - (q3 + q11)) fun h =>
     Tropic.Op.sub q6 q12 (q2 - (q3 + q11)))))) }
   have q19 := Tropic.spot_intro q6 q18 4 (Tropic.Step.cost q6 q7) 35 rfl rfl
   let q20 := Tropic.Mag.join q6 (Scale.v t.r) q7
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q20)
   let q22 := Tropic.Step.two q6
   have q23 := Tropic.Mag.weak q6 q18 q20 q22 q7 (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q6 q18 3 q7 35 rfl rfl) (Tropic.Step.cost q6 q7) (Tropic.Pack.spot (Nat.pow 35 4)) q19 (Tropic.Step.cost_lb q6 q7)
     (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q20)
   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q21) _ q23
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q8 35 rfl rfl))) _ q24
   have q26 := @Bundle.grade _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f U V (Roof.fast t)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q12) (@Iff.refl _) q26
   have q28 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q7 35 rfl rfl) q9 (Tropic.Step.cmp_z _ _ _ _ q27) _ q25 q28
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q3 _ (@Tropic.spot_intro q6 q18 8 q3 35 rfl rfl) c _ (@Tropic.spot_intro q6 q18 9 c 35 rfl rfl) q4 _
     (@Tropic.spot_intro q6 q18 10 q4 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q13 _ (@Tropic.spot_intro q6 q18 11 q13 35 rfl rfl) q4 _ (@Tropic.spot_intro q6 q18 10 q4 35 rfl rfl) q2 _
     (@Tropic.spot_intro q6 q18 12 q2 35 rfl rfl) (@Tropic.Op.subRow q6 q2 q4)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 13 _ 35 rfl rfl) q13 _ (@Tropic.spot_intro q6 q18 11 q13 35 rfl rfl) q14 _ (@Tropic.spot_intro q6 q18 6 q14 35 rfl rfl)
     (@Tropic.Op.subRow q6 q14 q13)) _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q16 _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) q15 _ (@Tropic.spot_intro q6 q18 14 q15 35 rfl rfl) q14 _
     (@Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (@Tropic.Op.subRow q6 q14 q15)))
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 15 q17 35 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 c 35 rfl rfl) _ _ (Tropic.spot_intro q6 q18 16 q11 35 rfl rfl) (Tropic.Op.subRow q6 q11 c)
   have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 17 _ 35 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 15 q17 35 rfl rfl) _ _
     (@Tropic.spot_intro q6 q18 18 _ 35 rfl rfl) (@Tropic.Op.subRow q6 _ q17)))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 20 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 19 _ 35 rfl rfl) q2 _ (@Tropic.spot_intro q6 q18 12 q2 35 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _
     (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 21 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 20 _ 35 rfl rfl) q12 _ (Tropic.spot_intro q6 q18 5 q12 35 rfl rfl) (@Tropic.Op.subRow q6 q12 _)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 q3 _ (@Tropic.spot_intro q6 q18 8 q3 35 rfl rfl) q11 _ (Tropic.spot_intro q6 q18 16 q11 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 19 _ 35 rfl rfl) rfl) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32) _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
   have q38 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q15)
   have q39 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q18 14 q15 35 rfl rfl) q38
   have q41 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q16 _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) q15 _ (Tropic.spot_intro q6 q18 14 q15 35 rfl rfl) q14 _
     (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (@Tropic.Op.subRow q6 q14 q15)))
   have q42 := Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q6 q18 14 q15 35 rfl rfl) rfl
   have q63 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) 35 rfl rfl
   have q71 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q6 q18 17 _ 35 rfl rfl) (Tropic.Op.maxX q6 q17 q15)
   have q74 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q6 q18 21 _ 35 rfl rfl) (@Tropic.Op.maxX q6 _ q15)
   have q86 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl)
   have q87 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q86)
   have q88 := Tropic.spot_intro q6 q18 2 (Scale.v σ) 35 rfl rfl
   have q90 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q86)
   have q93 := fun (q91 : Tropic.Good q6 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q91)
   have q102 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q20)
   have q110 := fun (q1 : ¬AlmostLE (Scale.v σ) q2 q4) => have q46 := (fun (q45 : ¬Tropic.Cmp q6 (Scale.v σ) q8 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46)
     (Tropic.Step.cmp_z _ _ _ _ q27) :); have q49 := (fun (q40 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q14 q13)) => have q43 := (Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl)
     (Tropic.Op.maxComp q6 q13 q15 q40) :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q42 (Tropic.Pack.spot (Nat.pow 35 7)) q43 :); (Tropic.Lin.finish q6 q18 false q14 false (Tropic.Pack.spot (Nat.pow 35 6))
     (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 0 (@Tropic.checked q6 q18 _ 35 rfl rfl) q47 :) :);
     have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q6 q18 13 _ 35 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 14)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q37) _ q52 :); have q57 := (fun (q55 : Tropic.Good q6 false false q16) =>
     Tropic.Lin.finish q6 q18 false q14 false (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (@Tropic.Lin.plus q6 q18 _ q14 _ q41 _
     (@Tropic.Lin.plus q6 q18 _ q14 _ q42 _ (@Tropic.Lin.ofGood q6 q18 _ q14 _ q16 _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) q55))) 0 (@Tropic.checked q6 q18 _ 35 rfl rfl) q47 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) _ _ (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q6 (Scale.v σ)) :); have q65 := (fun
     (q60 : ¬Tropic.Cmp q6 q22 q14 q16) => have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q42
     (Tropic.Pack.spot (Nat.pow 35 7)) q61 :); (Tropic.Lin.finish q6 q18 false q14 false (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7))))
     (Tropic.Lin.plus _ _ _ _ _ q41 _ q62) 0 q63 q47 :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) _ _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) (Classical.byContradiction q65) q47
     (Tropic.Mag.twoMark q6 (Scale.v σ)) :); have q69 := (fun (q54 : Tropic.Promo q6 true q16 (max q17 0)) => have q58 := (Tropic.Step.cmp_link _ q22 _ _ (@Tropic.Step.promo_cmp q6 q16 _ _ q54) q57 :); have q67 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q6 q18 _ q22 q16 _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 18 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q6 q16 _ _ q54) q57 (@Tropic.Mag.twoMark q6 _)) _ q66 :);
     have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q18 18 _ 35 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q58 _ (Tropic.Mag.plus _ _ _ _ q59 _ q67)
     (@Tropic.checked q6 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q18 18 _ 35 rfl rfl) q69 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 18))) q70 (Tropic.Pack.spot (Nat.pow 35 17)) q71 :); have q82 := (fun (q77 : Tropic.Good q6 true true q16) => have q78 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxY q6 q13 q15) q77 :);
     have q79 := (Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q42 (Tropic.Pack.spot (Nat.pow 35 7)) q79 :);
     (Tropic.Lin.finish q6 q18 false q14 false (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q80) 0 q63 q47 :) :);
     have q84 := (fun (q30 : ¬Tropic.Promo q6 true q16 q12) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q12 35 rfl rfl) q30 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 5))) q73 (Tropic.Pack.spot (Nat.pow 35 21)) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q53 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) :); (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8))
     (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot
     (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))
     (Tropic.Pack.spot (Nat.pow 35 21))))) q76 0 (@Tropic.checked q6 q18 _ 35 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q99 := (fun (q89 : Tropic.Cmp q6 q22 q10 q8) =>
     have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) q89 q93 (Tropic.Mag.twoMark q6 q7) :); have q95 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q6 q18 0 q10 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q90 _ q94) (@Tropic.checked q6 q18 _ 35 rfl rfl) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q27) q95 :); have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.plus q6 q18 q7 _ (@Tropic.Mag.weak q6 q18 q7 q22 q16 _
     (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) q12 _ (Tropic.spot_intro q6 q18 5 q12 35 rfl rfl) q85 q57 (Tropic.Mag.twoMark q6 q7)) _ (@Tropic.Mag.weak q6 q18 q7 q22 q14 _ (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) q16 _
     (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) (Classical.byContradiction q65) q47 (Tropic.Mag.twoMark q6 q7))) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q12 35 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) q27 (Tropic.Step.cmp_link _ q22 _ _ q85 q57) _ q97 (@Tropic.checked q6 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :); have q100 := (Tropic.Mag.weak _ _ _ q22 _ _
     (Tropic.spot_intro q6 q18 0 q10 35 rfl rfl) _ _ q88 (Tropic.Step.cost_ub _ _ q99) q93 (Tropic.Mag.twoMark q6 q20) :); have q101 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_ub _ _ q99) q93 :);
     have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q88 _ _ (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) (@And.left _ _ h) q101 q102 :); have q104 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.plus _ _ _ _ q100 _ q103) :);
     have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q10 35 rfl rfl) _ q104 (@Tropic.checked q6 q18 _ 35 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q27) q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q6 q18 q20 _ (@Tropic.Mag.weak q6 q18 q20 q22 q16 _
     (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) q12 _ (Tropic.spot_intro q6 q18 5 q12 35 rfl rfl) q85 q57 (Tropic.Mag.twoMark q6 q20)) _ (@Tropic.Mag.weak q6 q18 q20 q22 q14 _ (Tropic.spot_intro q6 q18 6 q14 35 rfl rfl) q16 _
     (Tropic.spot_intro q6 q18 7 q16 35 rfl rfl) (Classical.byContradiction q65) q47 (Tropic.Mag.twoMark q6 q20))) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q12 35 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 1 q8 35 rfl rfl) q27 (Tropic.Step.cmp_link _ q22 _ _ q85 q57) _ q107 (@Tropic.checked q6 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q108) :)
   exact Classical.byContradiction q110)

theorem Budget.push_inj (h : a.Budget σ b f c) (hi : f.Injective) (U : X.Sub) :
    a.d U ≤ₐ[σ.v] b.d (f.image U) + c := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a U)
   let q3 := Scale.R.val (d b (Hom.image f U))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v t.h
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.r) q6 q7) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q9 := Tropic.Step.cost q5 (Scale.v σ)
   let q10 := Scale.R.val (Bundle.pole a b f)
   let q11 := max (q2 - (q3 + q10)) 0
   let q12 := q2 - (q3 + c)
   let q13 := max q12 0
   let q14 := Tropic.Step.zero q5
   let q15 := Tropic.Op.sub q5 q13 q14
   let q16 := q10 - c
   let q17 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.v σ) (Tropic.fork q5 3 (fun h => q6) fun h =>
                                      Tropic.Step.cost q5 q6))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q11) (Tropic.fork q5 6 (fun h => q13) fun h => q15)) (Tropic.fork q5 8 (fun h => q3) (Tropic.fork q5 9 (fun h => c) fun h =>
                                      q3 + c)))) (Tropic.fork q5 15 (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q12) fun h => q2) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q13 q12) (Tropic.fork q5 14 (fun h => q14) fun h => q16)))
     (Tropic.fork q5 18 (Tropic.fork q5 16 (fun h => q10) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 (max q16 0) q16) fun h => max q16 0)) (Tropic.fork q5 19 (fun h => q3 + q10) (Tropic.fork q5 20 (fun h => q2 - (q3 + q10)) fun h =>
     Tropic.Op.sub q5 q11 (q2 - (q3 + q10)))))) }
   have q18 := Tropic.spot_intro q5 q17 4 (Tropic.Step.cost q5 q6) 35 rfl rfl
   let q19 := Tropic.Mag.join q5 (Scale.v t.r) q6
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q19)
   let q21 := Tropic.Step.two q5
   have q22 := Tropic.Mag.weak q5 q17 q19 q21 q6 (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q5 q17 3 q6 35 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 35 4)) q18 (Tropic.Step.cost_lb q5 q6)
     (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q19)
   have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q20) _ q22
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q7 35 rfl rfl))) _ q23
   have q25 := @Bundle.push_inj _ _ _ _ _ _ _ _ _ X' Y' a b qi1 qi2 _ hi U (Roof.fast t)
   have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q11) (@Iff.refl _) q25
   have q27 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
   have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q6 35 rfl rfl) q8 (Tropic.Step.cmp_z _ _ _ _ q26) _ q24 q27
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q3 _ (@Tropic.spot_intro q5 q17 8 q3 35 rfl rfl) c _ (@Tropic.spot_intro q5 q17 9 c 35 rfl rfl) _ _
     (@Tropic.spot_intro q5 q17 10 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q12 _ (@Tropic.spot_intro q5 q17 11 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 10 _ 35 rfl rfl) q2 _
     (@Tropic.spot_intro q5 q17 12 q2 35 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 13 _ 35 rfl rfl) q12 _ (@Tropic.spot_intro q5 q17 11 q12 35 rfl rfl) q13 _ (@Tropic.spot_intro q5 q17 6 q13 35 rfl rfl)
     (@Tropic.Op.subRow q5 q13 q12)) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q15 _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) q14 _ (@Tropic.spot_intro q5 q17 14 q14 35 rfl rfl) q13 _
     (@Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (@Tropic.Op.subRow q5 q13 q14)))
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 15 q16 35 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 c 35 rfl rfl) _ _ (Tropic.spot_intro q5 q17 16 q10 35 rfl rfl) (Tropic.Op.subRow q5 q10 c)
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 17 _ 35 rfl rfl) q16 _ (Tropic.spot_intro q5 q17 15 q16 35 rfl rfl) _ _
     (@Tropic.spot_intro q5 q17 18 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ q16)))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 20 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 19 _ 35 rfl rfl) q2 _ (@Tropic.spot_intro q5 q17 12 q2 35 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _
     (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 21 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 20 _ 35 rfl rfl) q11 _ (Tropic.spot_intro q5 q17 5 q11 35 rfl rfl) (@Tropic.Op.subRow q5 q11 _)))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q17 q3 _ (@Tropic.spot_intro q5 q17 8 q3 35 rfl rfl) q10 _ (Tropic.spot_intro q5 q17 16 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 19 _ 35 rfl rfl) rfl) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q35)
   have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q14)
   have q38 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q5 q17 14 q14 35 rfl rfl) q37
   have q40 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q15 _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) q14 _ (Tropic.spot_intro q5 q17 14 q14 35 rfl rfl) q13 _
     (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (@Tropic.Op.subRow q5 q13 q14)))
   have q41 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q5 q17 14 q14 35 rfl rfl) rfl
   have q62 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) 35 rfl rfl
   have q70 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q5 q17 17 _ 35 rfl rfl) (Tropic.Op.maxX q5 q16 q14)
   have q73 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q5 q17 21 _ 35 rfl rfl) (@Tropic.Op.maxX q5 _ q14)
   have q85 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl)
   have q86 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q85)
   have q87 := Tropic.spot_intro q5 q17 2 (Scale.v σ) 35 rfl rfl
   have q89 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q85)
   have q92 := fun (q90 : Tropic.Good q5 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q90)
   have q101 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q19)
   have q109 := fun (q1 : ¬AlmostLE (Scale.v σ) q2 (q3 + c)) => have q45 := (fun (q44 : ¬Tropic.Cmp q5 (Scale.v σ) q7 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45)
     (Tropic.Step.cmp_z _ _ _ _ q26) :); have q48 := (fun (q39 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q13 q12)) => have q42 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl)
     (Tropic.Op.maxComp q5 q12 q14 q39) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q41 (Tropic.Pack.spot (Nat.pow 35 7)) q42 :); (Tropic.Lin.finish q5 q17 false q13 false (Tropic.Pack.spot (Nat.pow 35 6))
     (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0 (@Tropic.checked q5 q17 _ 35 rfl rfl) q46 :) :);
     have q49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q17 13 _ 35 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 14)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q36) _ q51 :); have q56 := (fun (q54 : Tropic.Good q5 false false q15) =>
     Tropic.Lin.finish q5 q17 false q13 false (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (@Tropic.Lin.plus q5 q17 _ q13 _ q40 _
     (@Tropic.Lin.plus q5 q17 _ q13 _ q41 _ (@Tropic.Lin.ofGood q5 q17 _ q13 _ q15 _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) q54))) 0 (@Tropic.checked q5 q17 _ 35 rfl rfl) q46 :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) _ _ (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q5 (Scale.v σ)) :); have q64 := (fun
     (q59 : ¬Tropic.Cmp q5 q21 q13 q15) => have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q41
     (Tropic.Pack.spot (Nat.pow 35 7)) q60 :); (Tropic.Lin.finish q5 q17 false q13 false (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7))))
     (Tropic.Lin.plus _ _ _ _ _ q40 _ q61) 0 q62 q46 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) _ _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) (Classical.byContradiction q64) q46
     (Tropic.Mag.twoMark q5 (Scale.v σ)) :); have q68 := (fun (q53 : Tropic.Promo q5 true q15 (max q16 0)) => have q57 := (Tropic.Step.cmp_link _ q21 _ _ (@Tropic.Step.promo_cmp q5 q15 _ _ q53) q56 :); have q66 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q5 q17 _ q21 q15 _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 18 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q5 q15 _ _ q53) q56 (@Tropic.Mag.twoMark q5 _)) _ q65 :);
     have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q17 18 _ 35 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q57 _ (Tropic.Mag.plus _ _ _ _ q58 _ q66)
     (@Tropic.checked q5 q17 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q17 18 _ 35 rfl rfl) q68 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 18))) q69 (Tropic.Pack.spot (Nat.pow 35 17)) q70 :); have q81 := (fun (q76 : Tropic.Good q5 true true q15) => have q77 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q5 q12 q14) q76 :);
     have q78 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q41 (Tropic.Pack.spot (Nat.pow 35 7)) q78 :);
     (Tropic.Lin.finish q5 q17 false q13 false (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q79) 0 q62 q46 :) :);
     have q83 := (fun (q29 : ¬Tropic.Promo q5 true q15 q11) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q11 35 rfl rfl) q29 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 5))) q72 (Tropic.Pack.spot (Nat.pow 35 21)) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ q52 _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) :); (Tropic.Lin.finish q5 q17 true q15 true (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8))
     (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot
     (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))
     (Tropic.Pack.spot (Nat.pow 35 21))))) q75 0 (@Tropic.checked q5 q17 _ 35 rfl rfl) q81 :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :); have q98 := (fun (q88 : Tropic.Cmp q5 q21 q9 q7) =>
     have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q9 35 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) q88 q92 (Tropic.Mag.twoMark q5 q6) :); have q94 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q17 0 q9 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q89 _ q93) (@Tropic.checked q5 q17 _ 35 rfl rfl) :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q26) q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ q95 _ (@Tropic.Mag.plus q5 q17 q6 _ (@Tropic.Mag.weak q5 q17 q6 q21 q15 _
     (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) q11 _ (Tropic.spot_intro q5 q17 5 q11 35 rfl rfl) q84 q56 (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q17 q6 q21 q13 _ (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) q15 _
     (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) (Classical.byContradiction q64) q46 (Tropic.Mag.twoMark q5 q6))) :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q11 35 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) q26 (Tropic.Step.cmp_link _ q21 _ _ q84 q56) _ q96 (@Tropic.checked q5 q17 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :) :); have q99 := (Tropic.Mag.weak _ _ _ q21 _ _
     (Tropic.spot_intro q5 q17 0 q9 35 rfl rfl) _ _ q87 (Tropic.Step.cost_ub _ _ q98) q92 (Tropic.Mag.twoMark q5 q19) :); have q100 := (Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.cost_ub _ _ q98) q92 :);
     have q102 := (Tropic.Mag.weak _ _ _ _ _ _ q87 _ _ (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) (@And.left _ _ h) q100 q101 :); have q103 := (Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q99 _ q102) :);
     have q104 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q9 35 rfl rfl) _ q103 (@Tropic.checked q5 q17 _ 35 rfl rfl) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q26) q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.plus q5 q17 q19 _ (@Tropic.Mag.weak q5 q17 q19 q21 q15 _
     (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) q11 _ (Tropic.spot_intro q5 q17 5 q11 35 rfl rfl) q84 q56 (Tropic.Mag.twoMark q5 q19)) _ (@Tropic.Mag.weak q5 q17 q19 q21 q13 _ (Tropic.spot_intro q5 q17 6 q13 35 rfl rfl) q15 _
     (Tropic.spot_intro q5 q17 7 q15 35 rfl rfl) (Classical.byContradiction q64) q46 (Tropic.Mag.twoMark q5 q19))) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q11 35 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 1 q7 35 rfl rfl) q26 (Tropic.Step.cmp_link _ q21 _ _ q84 q56) _ q106 (@Tropic.checked q5 q17 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q107) :)
   exact Classical.byContradiction q109)

theorem Budget.change {b : W.Bundle X Y'}
    (h : a.Budget σ b (Hom.id _) c) (U : X.Sub) :
    a.d U ≤ₐ[σ.v] b.d U + c := by
  have e : (Hom.id _).image U = U := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  simpa only [e] using h.push_inj (by intro _ _ _; simp) U

theorem Budget.pair {g : X ⟶ₕ Z} (h : a.Budget σ b f c) (k : a.Budget σ d g e) :
    a.Budget σ (b ×ᵥ d) (f.pair g) (c+e) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v t.h
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) q4 q5) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q7 := Tropic.Step.cost q3 (Scale.v σ)
   let q8 := Scale.R.val (Bundle.pole a (prod b d) (Hom.pair f g))
   let q9 := Scale.R.val (Bundle.pole a b f)
   let q10 := Scale.R.val (Bundle.pole a d g)
   let q11 := max (q8 - (q9 + q10)) 0
   let q12 := q8 - (c + e)
   let q13 := max q12 0
   let q14 := Tropic.Step.zero q3
   let q15 := Tropic.Op.sub q3 q13 q14
   let q16 := q9 - c
   let q17 := q10 - e
   let q18 : (Tropic.Basis q3) := { base := 43, env := Tropic.fork q3 12 (Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q5) fun h => Scale.v σ)) (Tropic.fork q3 3 (fun h => q4)
                                      (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q4) fun h => q11))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q13) (Tropic.fork q3 7 (fun h => q15) fun h => c)) (Tropic.fork q3 10 (Tropic.fork q3 9
                                      (fun h => e) fun h => c + e) (Tropic.fork q3 11 (fun h => q12) fun h => q8)))) (Tropic.fork q3 18 (Tropic.fork q3 15 (Tropic.fork q3 13 (fun h => Tropic.Op.sub q3 q13 q12) (Tropic.fork q3 14 (fun h =>
     q14) fun h => q16)) (Tropic.fork q3 16 (fun h => q9) (Tropic.fork q3 17 (fun h => Tropic.Op.sub q3 (max q16 0) q16) fun h => max q16 0))) (Tropic.fork q3 21 (Tropic.fork q3 19 (fun h => q17) (Tropic.fork q3 20 (fun h => q10) fun h =>
     Tropic.Op.sub q3 (max q17 0) q17)) (Tropic.fork q3 23 (Tropic.fork q3 22 (fun h => max q17 0) fun h => q9 + q10) (Tropic.fork q3 24 (fun h => q8 - (q9 + q10)) fun h => Tropic.Op.sub q3 q11 (q8 - (q9 + q10)))))) }
   have q19 := Tropic.spot_intro q3 q18 4 (Tropic.Step.cost q3 q4) 43 rfl rfl
   let q20 := Tropic.Mag.join q3 (Scale.v t.r) q4
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q20)
   let q22 := Tropic.Step.two q3
   have q23 := Tropic.Mag.weak q3 q18 q20 q22 q4 (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q3 q18 3 q4 43 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 43 4)) q19 (Tropic.Step.cost_lb q3 q4)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 q20)
   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q21) _ q23
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q5 43 rfl rfl))) _ q24
   have q26 := @pole_pair _ _ _ _ _ _ _ X Y Z X' Y' Z' a b d qi1 qi2 f g (Roof.fast t)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q11) (@Iff.refl _) q26
   have q28 := Tropic.checked q3 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 3 q4 43 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q27) _ q25 q28
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 c _ (@Tropic.spot_intro q3 q18 8 c 43 rfl rfl) e _ (@Tropic.spot_intro q3 q18 9 e 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q18 10 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q12 _ (@Tropic.spot_intro q3 q18 11 q12 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 10 _ 43 rfl rfl) q8 _
     (@Tropic.spot_intro q3 q18 12 q8 43 rfl rfl) (@Tropic.Op.subRow q3 q8 _)))
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q18 15 q16 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 8 c 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 16 q9 43 rfl rfl) (Tropic.Op.subRow q3 q9 c)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q14 _ (@Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) q13 _
     (@Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (@Tropic.Op.subRow q3 q13 q14))) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 13 _ 43 rfl rfl) q12 _ (@Tropic.spot_intro q3 q18 11 q12 43 rfl rfl) q13 _ (@Tropic.spot_intro q3 q18 6 q13 43 rfl rfl)
     (@Tropic.Op.subRow q3 q13 q12)) _ q33
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q18 19 q17 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 9 e 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 20 q10 43 rfl rfl) (Tropic.Op.subRow q3 q10 e)
   have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 21 _ 43 rfl rfl) q17 _ (Tropic.spot_intro q3 q18 19 q17 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ q17)))
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 17 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q3 q18 15 q16 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl)
     (@Tropic.Op.subRow q3 _ q16))) _ q36
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 23 _ 43 rfl rfl) q8 _ (@Tropic.spot_intro q3 q18 12 q8 43 rfl rfl) (@Tropic.Op.subRow q3 q8 _)) _
     (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 25 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 24 _ 43 rfl rfl) q11 _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) (@Tropic.Op.subRow q3 q11 _)))
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q18 q9 _ (Tropic.spot_intro q3 q18 16 q9 43 rfl rfl) q10 _ (Tropic.spot_intro q3 q18 20 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 23 _ 43 rfl rfl) rfl) _ q38
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
   have q41 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q14)
   have q42 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) q41
   have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q40) (Tropic.Pack.spot (Nat.pow 43 14)) q42
   have q45 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q14 _ (Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) q13 _
     (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (@Tropic.Op.subRow q3 q13 q14)))
   have q46 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) rfl
   have q66 := Tropic.checked q3 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 1))) 43 rfl rfl
   have q80 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 17 _ 43 rfl rfl) (Tropic.Op.maxX q3 q16 q14)
   have q83 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 25 _ 43 rfl rfl) (@Tropic.Op.maxX q3 _ q14)
   have q85 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 21 _ 43 rfl rfl) (Tropic.Op.maxX q3 q17 q14)
   have q97 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl)
   have q98 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q97)
   have q99 := Tropic.spot_intro q3 q18 2 (Scale.v σ) 43 rfl rfl
   have q101 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q97)
   have q104 := fun (q102 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q102)
   have q112 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q20)
   have q121 := fun (q1 : ¬Budget a σ (prod b d) (Hom.pair f g) (c + e)) => have q51 := (fun (q49 : ¬Tropic.Cmp q3 (Scale.v σ) q5 q13) => q1 (@And.intro _ _ (@And.left _ _ k) (@Iff.mpr _ _ (@Iff.refl _) q49)) :);
     have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q54 := (fun (q44 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q13 q12)) =>
     have q47 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) (Tropic.Op.maxComp q3 q12 q14 q44) :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q46 (Tropic.Pack.spot
     (Nat.pow 43 7)) q47 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0
     (@Tropic.checked q3 q18 _ 43 rfl rfl) q52 :) :); have q55 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q54) :); have q56 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q3 q18 13 _ 43 rfl rfl) q55 :);
     have q60 := (fun (q58 : Tropic.Good q3 false false q15) => Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7))))
     (@Tropic.Lin.plus q3 q18 _ q13 _ q45 _ (@Tropic.Lin.plus q3 q18 _ q13 _ q46 _ (@Tropic.Lin.ofGood q3 q18 _ q13 _ q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q58))) 0 (@Tropic.checked q3 q18 _ 43 rfl rfl) q52 :);
     have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q3
     (Scale.v σ)) :); have q68 := (fun (q63 : ¬Tropic.Cmp q3 q22 q13 q15) => have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 43 14)) q46 (Tropic.Pack.spot (Nat.pow 43 7)) q64 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
     (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q65) 0 q66 q52 :) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl)
     (Classical.byContradiction q68) q52 (Tropic.Mag.twoMark q3 (Scale.v σ)) :); have q72 := (fun (q57 : Tropic.Promo q3 true q15 (max q16 0)) => have q61 := (Tropic.Step.cmp_link _ q22 _ _ (@Tropic.Step.promo_cmp q3 q15 _ _ q57) q60 :);
     have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q18 _ q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q3 q15 _ _ q57) q60
     (@Tropic.Mag.twoMark q3 _)) _ q69 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q61 _
     (Tropic.Mag.plus _ _ _ _ q62 _ q70) (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl) q72 :);
     have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q73 :); have q78 := (fun (q75 : Tropic.Promo q3 true q15 (max q17 0)) =>
     have q76 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q3 q18 _ _ (@Tropic.Mag.weak q3 q18 _ q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl)
     (@Tropic.Step.promo_cmp q3 q15 _ _ q75) q60 (Tropic.Mag.twoMark q3 (Scale.v σ))) _ q69) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ k)) (@Tropic.Step.cmp_link q3 q22 q15 _ (@Tropic.Step.promo_cmp q3 q15 _ _ q75) q60) _ q76 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
     have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl) q78 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 17)) q80 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 22))) q79 :); have q93 := (fun (q88 : Tropic.Good q3 true true q15) => have q89 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q3 q12 q14) q88 :); have q90 := (Tropic.Lin.ofGood _ _ false q13 false _ _
     (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q46 (Tropic.Pack.spot (Nat.pow 43 7)) q90 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot
     (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q91) 0 q66 q52 :) :); have q95 := (fun
     (q30 : ¬Tropic.Promo q3 true q15 q11) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) q30 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q82
     (Tropic.Pack.spot (Nat.pow 43 25)) q83 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 21)) q85 _ q84 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q43 _ q74) _
     (Tropic.Lin.plus _ _ _ _ _ q81 _ q86) :); (Tropic.Lin.finish q3 q18 true q15 true (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot
     (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
     (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))))))))
     (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.spot (Nat.pow 43 25)))))) q87 0
     (@Tropic.checked q3 q18 _ 43 rfl rfl) q93 :) :); have q96 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95) :); have q110 := (fun (q100 : Tropic.Cmp q3 q22 q7 q5) => have q105 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) q100 q104 (Tropic.Mag.twoMark q3 q4) :); have q106 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q101 _ q105) (@Tropic.checked q3 q18 _ 43 rfl rfl) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl)
     (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) q106 :); have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q3 q18 q4 _ (@Tropic.Mag.weak q3 q18 q4 q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q11 _
     (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) q96 q60 (Tropic.Mag.twoMark q3 q4)) _ (@Tropic.Mag.weak q3 q18 q4 q22 q13 _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl)
     (Classical.byContradiction q68) q52 (Tropic.Mag.twoMark q3 q4))) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) q27
     (Tropic.Step.cmp_link _ q22 _ _ q96 q60) _ q108 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_ub _ _ q110) q104 :);
     have q113 := (Tropic.Mag.weak _ _ _ _ _ _ q99 _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) (@And.left _ _ k) q111 q112 :); have q114 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _ _ q99
     (Tropic.Step.cost_ub _ _ q110) q104 (Tropic.Mag.twoMark q3 q20) :); have q115 := (Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.plus _ _ _ _ q113 _ q114) :); have q116 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _ q115 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl)
     (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) q116 :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q3 q18 q20 _ (@Tropic.Mag.weak q3 q18 q20 q22 q15 _
     (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q11 _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) q96 q60 (Tropic.Mag.twoMark q3 q20)) _ (@Tropic.Mag.weak q3 q18 q20 q22 q13 _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) q15 _
     (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) (Classical.byContradiction q68) q52 (Tropic.Mag.twoMark q3 q20))) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) q27 (Tropic.Step.cmp_link _ q22 _ _ q96 q60) _ q118 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q119) :)
   exact Classical.byContradiction q121)

theorem Budget.copair {g : Z ⟶ₕ Y} (h : a.Budget σ b f c) (k : d.Budget σ b g e) :
    (a ×ᵥ d).Budget σ b (f.copair g) (c+e) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v t.h
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) q4 q5) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q7 := Tropic.Step.cost q3 (Scale.v σ)
   let q8 := Scale.R.val (Bundle.pole (prod a d) b (Hom.copair f g))
   let q9 := Scale.R.val (Bundle.pole a b f)
   let q10 := Scale.R.val (Bundle.pole d b g)
   let q11 := max (q8 - (q9 + q10)) 0
   let q12 := q8 - (c + e)
   let q13 := max q12 0
   let q14 := Tropic.Step.zero q3
   let q15 := Tropic.Op.sub q3 q13 q14
   let q16 := q9 - c
   let q17 := q10 - e
   let q18 : (Tropic.Basis q3) := { base := 43, env := Tropic.fork q3 12 (Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q5) fun h => Scale.v σ)) (Tropic.fork q3 3 (fun h => q4)
                                      (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q4) fun h => q11))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q13) (Tropic.fork q3 7 (fun h => q15) fun h => c)) (Tropic.fork q3 10 (Tropic.fork q3 9
                                      (fun h => e) fun h => c + e) (Tropic.fork q3 11 (fun h => q12) fun h => q8)))) (Tropic.fork q3 18 (Tropic.fork q3 15 (Tropic.fork q3 13 (fun h => Tropic.Op.sub q3 q13 q12) (Tropic.fork q3 14 (fun h =>
     q14) fun h => q16)) (Tropic.fork q3 16 (fun h => q9) (Tropic.fork q3 17 (fun h => Tropic.Op.sub q3 (max q16 0) q16) fun h => max q16 0))) (Tropic.fork q3 21 (Tropic.fork q3 19 (fun h => q17) (Tropic.fork q3 20 (fun h => q10) fun h =>
     Tropic.Op.sub q3 (max q17 0) q17)) (Tropic.fork q3 23 (Tropic.fork q3 22 (fun h => max q17 0) fun h => q9 + q10) (Tropic.fork q3 24 (fun h => q8 - (q9 + q10)) fun h => Tropic.Op.sub q3 q11 (q8 - (q9 + q10)))))) }
   have q19 := Tropic.spot_intro q3 q18 4 (Tropic.Step.cost q3 q4) 43 rfl rfl
   let q20 := Tropic.Mag.join q3 (Scale.v t.r) q4
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q20)
   let q22 := Tropic.Step.two q3
   have q23 := Tropic.Mag.weak q3 q18 q20 q22 q4 (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q3 q18 3 q4 43 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 43 4)) q19 (Tropic.Step.cost_lb q3 q4)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 q20)
   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q21) _ q23
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q5 43 rfl rfl))) _ q24
   have q26 := @pole_copair _ _ _ _ _ _ _ X Z Y X' Z' Y' a d b qi1 qi2 f g (Roof.fast t)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q11) (@Iff.refl _) q26
   have q28 := Tropic.checked q3 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 3 q4 43 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q27) _ q25 q28
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 c _ (@Tropic.spot_intro q3 q18 8 c 43 rfl rfl) e _ (@Tropic.spot_intro q3 q18 9 e 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q18 10 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q12 _ (@Tropic.spot_intro q3 q18 11 q12 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 10 _ 43 rfl rfl) q8 _
     (@Tropic.spot_intro q3 q18 12 q8 43 rfl rfl) (@Tropic.Op.subRow q3 q8 _)))
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q18 15 q16 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 8 c 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 16 q9 43 rfl rfl) (Tropic.Op.subRow q3 q9 c)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q14 _ (@Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) q13 _
     (@Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (@Tropic.Op.subRow q3 q13 q14))) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 13 _ 43 rfl rfl) q12 _ (@Tropic.spot_intro q3 q18 11 q12 43 rfl rfl) q13 _ (@Tropic.spot_intro q3 q18 6 q13 43 rfl rfl)
     (@Tropic.Op.subRow q3 q13 q12)) _ q33
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q18 19 q17 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 9 e 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 20 q10 43 rfl rfl) (Tropic.Op.subRow q3 q10 e)
   have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 21 _ 43 rfl rfl) q17 _ (Tropic.spot_intro q3 q18 19 q17 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ q17)))
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 17 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q3 q18 15 q16 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl)
     (@Tropic.Op.subRow q3 _ q16))) _ q36
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 23 _ 43 rfl rfl) q8 _ (@Tropic.spot_intro q3 q18 12 q8 43 rfl rfl) (@Tropic.Op.subRow q3 q8 _)) _
     (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 25 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 24 _ 43 rfl rfl) q11 _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) (@Tropic.Op.subRow q3 q11 _)))
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q18 q9 _ (Tropic.spot_intro q3 q18 16 q9 43 rfl rfl) q10 _ (Tropic.spot_intro q3 q18 20 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 23 _ 43 rfl rfl) rfl) _ q38
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
   have q41 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q14)
   have q42 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) q41
   have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q40) (Tropic.Pack.spot (Nat.pow 43 14)) q42
   have q45 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q14 _ (Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) q13 _
     (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (@Tropic.Op.subRow q3 q13 q14)))
   have q46 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q3 q18 14 q14 43 rfl rfl) rfl
   have q66 := Tropic.checked q3 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 1))) 43 rfl rfl
   have q80 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 17 _ 43 rfl rfl) (Tropic.Op.maxX q3 q16 q14)
   have q83 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 25 _ 43 rfl rfl) (@Tropic.Op.maxX q3 _ q14)
   have q85 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 21 _ 43 rfl rfl) (Tropic.Op.maxX q3 q17 q14)
   have q97 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl)
   have q98 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q97)
   have q99 := Tropic.spot_intro q3 q18 2 (Scale.v σ) 43 rfl rfl
   have q101 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q97)
   have q104 := fun (q102 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q102)
   have q112 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q20)
   have q121 := fun (q1 : ¬Budget (prod a d) σ b (Hom.copair f g) (c + e)) => have q51 := (fun (q49 : ¬Tropic.Cmp q3 (Scale.v σ) q5 q13) => q1 (@And.intro _ _ (@And.left _ _ k) (@Iff.mpr _ _ (@Iff.refl _) q49)) :);
     have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q54 := (fun (q44 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q13 q12)) =>
     have q47 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) (Tropic.Op.maxComp q3 q12 q14 q44) :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q46 (Tropic.Pack.spot
     (Nat.pow 43 7)) q47 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0
     (@Tropic.checked q3 q18 _ 43 rfl rfl) q52 :) :); have q55 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q54) :); have q56 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q3 q18 13 _ 43 rfl rfl) q55 :);
     have q60 := (fun (q58 : Tropic.Good q3 false false q15) => Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7))))
     (@Tropic.Lin.plus q3 q18 _ q13 _ q45 _ (@Tropic.Lin.plus q3 q18 _ q13 _ q46 _ (@Tropic.Lin.ofGood q3 q18 _ q13 _ q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q58))) 0 (@Tropic.checked q3 q18 _ 43 rfl rfl) q52 :);
     have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q3
     (Scale.v σ)) :); have q68 := (fun (q63 : ¬Tropic.Cmp q3 q22 q13 q15) => have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 43 14)) q46 (Tropic.Pack.spot (Nat.pow 43 7)) q64 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
     (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q65) 0 q66 q52 :) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl)
     (Classical.byContradiction q68) q52 (Tropic.Mag.twoMark q3 (Scale.v σ)) :); have q72 := (fun (q57 : Tropic.Promo q3 true q15 (max q16 0)) => have q61 := (Tropic.Step.cmp_link _ q22 _ _ (@Tropic.Step.promo_cmp q3 q15 _ _ q57) q60 :);
     have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q18 _ q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q3 q15 _ _ q57) q60
     (@Tropic.Mag.twoMark q3 _)) _ q69 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q61 _
     (Tropic.Mag.plus _ _ _ _ q62 _ q70) (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 18 _ 43 rfl rfl) q72 :);
     have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q73 :); have q78 := (fun (q75 : Tropic.Promo q3 true q15 (max q17 0)) =>
     have q76 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q3 q18 _ _ (@Tropic.Mag.weak q3 q18 _ q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl)
     (@Tropic.Step.promo_cmp q3 q15 _ _ q75) q60 (Tropic.Mag.twoMark q3 (Scale.v σ))) _ q69) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ k)) (@Tropic.Step.cmp_link q3 q22 q15 _ (@Tropic.Step.promo_cmp q3 q15 _ _ q75) q60) _ q76 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
     have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 22 _ 43 rfl rfl) q78 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 17)) q80 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 22))) q79 :); have q93 := (fun (q88 : Tropic.Good q3 true true q15) => have q89 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q3 q12 q14) q88 :); have q90 := (Tropic.Lin.ofGood _ _ false q13 false _ _
     (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q46 (Tropic.Pack.spot (Nat.pow 43 7)) q90 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot
     (Nat.pow 43 6)) (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q91) 0 q66 q52 :) :); have q95 := (fun
     (q30 : ¬Tropic.Promo q3 true q15 q11) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) q30 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q82
     (Tropic.Pack.spot (Nat.pow 43 25)) q83 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 21)) q85 _ q84 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q43 _ q74) _
     (Tropic.Lin.plus _ _ _ _ _ q81 _ q86) :); (Tropic.Lin.finish q3 q18 true q15 true (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot
     (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
     (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))))))))
     (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.spot (Nat.pow 43 25)))))) q87 0
     (@Tropic.checked q3 q18 _ 43 rfl rfl) q93 :) :); have q96 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95) :); have q110 := (fun (q100 : Tropic.Cmp q3 q22 q7 q5) => have q105 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) q100 q104 (Tropic.Mag.twoMark q3 q4) :); have q106 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q101 _ q105) (@Tropic.checked q3 q18 _ 43 rfl rfl) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl)
     (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) q106 :); have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q3 q18 q4 _ (@Tropic.Mag.weak q3 q18 q4 q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q11 _
     (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) q96 q60 (Tropic.Mag.twoMark q3 q4)) _ (@Tropic.Mag.weak q3 q18 q4 q22 q13 _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) q15 _ (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl)
     (Classical.byContradiction q68) q52 (Tropic.Mag.twoMark q3 q4))) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) q27
     (Tropic.Step.cmp_link _ q22 _ _ q96 q60) _ q108 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_ub _ _ q110) q104 :);
     have q113 := (Tropic.Mag.weak _ _ _ _ _ _ q99 _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) (@And.left _ _ k) q111 q112 :); have q114 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _ _ q99
     (Tropic.Step.cost_ub _ _ q110) q104 (Tropic.Mag.twoMark q3 q20) :); have q115 := (Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.plus _ _ _ _ q113 _ q114) :); have q116 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q3 q18 0 q7 43 rfl rfl) _ q115 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl)
     (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q27) q116 :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q3 q18 q20 _ (@Tropic.Mag.weak q3 q18 q20 q22 q15 _
     (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) q11 _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) q96 q60 (Tropic.Mag.twoMark q3 q20)) _ (@Tropic.Mag.weak q3 q18 q20 q22 q13 _ (Tropic.spot_intro q3 q18 6 q13 43 rfl rfl) q15 _
     (Tropic.spot_intro q3 q18 7 q15 43 rfl rfl) (Classical.byContradiction q68) q52 (Tropic.Mag.twoMark q3 q20))) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q3 q18 1 q5 43 rfl rfl) q27 (Tropic.Step.cmp_link _ q22 _ _ q96 q60) _ q118 (@Tropic.checked q3 q18 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q119) :)
   exact Classical.byContradiction q121)

theorem Budget.add {g : X ⟶ₕ Y} (h : a.Budget σ b f c) (k : a.Budget σ b g e) :
    a.Budget σ b (f+g) (c+e) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v t.h
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) q4 q5) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q7 := Tropic.Step.cost q3 (Scale.v σ)
   let q8 := Scale.R.val (Bundle.pole a b f)
   let q9 := Scale.R.val (Bundle.pole a b g)
   let q10 := max (Scale.R.val (Bundle.pole a b (f + g)) - (q8 + q9)) 0
   let q11 := Scale.R.val (Bundle.pole a b (f + g)) - (c + e)
   let q12 := max q11 0
   let q13 := Tropic.Step.zero q3
   let q14 := Tropic.Op.sub q3 q12 q13
   let q15 := q8 - c
   let q16 := q9 - e
   let q17 : (Tropic.Basis q3) := { base := 43, env := Tropic.fork q3 12 (Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q5) fun h => Scale.v σ)) (Tropic.fork q3 3 (fun h => q4)
                                      (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q4) fun h => q10))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q12) (Tropic.fork q3 7 (fun h => q14) fun h => c)) (Tropic.fork q3 10 (Tropic.fork q3 9
                                      (fun h => e) fun h => c + e) (Tropic.fork q3 11 (fun h => q11) fun h => Scale.R.val (Bundle.pole a b (f + g)))))) (Tropic.fork q3 18 (Tropic.fork q3 15 (Tropic.fork q3 13 (fun h =>
     Tropic.Op.sub q3 q12 q11) (Tropic.fork q3 14 (fun h => q13) fun h => q15)) (Tropic.fork q3 16 (fun h => q8) (Tropic.fork q3 17 (fun h => Tropic.Op.sub q3 (max q15 0) q15) fun h => max q15 0))) (Tropic.fork q3 21 (Tropic.fork q3 19
     (fun h => q16) (Tropic.fork q3 20 (fun h => q9) fun h => Tropic.Op.sub q3 (max q16 0) q16)) (Tropic.fork q3 23 (Tropic.fork q3 22 (fun h => max q16 0) fun h => q8 + q9) (Tropic.fork q3 24 (fun h => Scale.R.val (Bundle.pole a b
     (f + g)) - (q8 + q9)) fun h => Tropic.Op.sub q3 q10 (Scale.R.val (Bundle.pole a b (f + g)) - (q8 + q9)))))) }
   have q18 := Tropic.spot_intro q3 q17 4 (Tropic.Step.cost q3 q4) 43 rfl rfl
   let q19 := Tropic.Mag.join q3 (Scale.v t.r) q4
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q19)
   let q21 := Tropic.Step.two q3
   have q22 := Tropic.Mag.weak q3 q17 q19 q21 q4 (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q3 q17 3 q4 43 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 43 4)) q18 (Tropic.Step.cost_lb q3 q4)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 q19)
   have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q20) _ q22
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q5 43 rfl rfl))) _ q23
   have q25 := @pole_add _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f g (Roof.fast t)
   have q26 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q10) (@Iff.refl _) q25
   have q27 := Tropic.checked q3 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) 43 rfl rfl
   have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 3 q4 43 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q26) _ q24 q27
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 c _ (@Tropic.spot_intro q3 q17 8 c 43 rfl rfl) e _ (@Tropic.spot_intro q3 q17 9 e 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q17 10 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 q11 _ (@Tropic.spot_intro q3 q17 11 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 10 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q17 12 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q17 15 q15 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 8 c 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 16 q8 43 rfl rfl) (Tropic.Op.subRow q3 q8 c)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q13 _ (@Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) q12 _
     (@Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (@Tropic.Op.subRow q3 q12 q13))) _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 13 _ 43 rfl rfl) q11 _ (@Tropic.spot_intro q3 q17 11 q11 43 rfl rfl) q12 _ (@Tropic.spot_intro q3 q17 6 q12 43 rfl rfl)
     (@Tropic.Op.subRow q3 q12 q11)) _ q32
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q17 19 q16 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 9 e 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 20 q9 43 rfl rfl) (Tropic.Op.subRow q3 q9 e)
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 21 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q3 q17 19 q16 43 rfl rfl) _ _
     (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ q16)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 17 _ 43 rfl rfl) q15 _ (Tropic.spot_intro q3 q17 15 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl)
     (@Tropic.Op.subRow q3 _ q15))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 23 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 12 _ 43 rfl rfl) (@Tropic.Op.subRow q3 _ _)) _
     (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 _ _ (@Tropic.spot_intro q3 q17 25 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 24 _ 43 rfl rfl) q10 _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) (@Tropic.Op.subRow q3 q10 _)))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q17 q8 _ (Tropic.spot_intro q3 q17 16 q8 43 rfl rfl) q9 _ (Tropic.spot_intro q3 q17 20 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 23 _ 43 rfl rfl) rfl) _ q37
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
   have q40 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q13)
   have q41 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) q40
   have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q39) (Tropic.Pack.spot (Nat.pow 43 14)) q41
   have q44 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q3 q17 _ (@Tropic.Lin.radd q3 q17 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q13 _ (Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) q12 _
     (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (@Tropic.Op.subRow q3 q12 q13)))
   have q45 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q3 q17 14 q13 43 rfl rfl) rfl
   have q65 := Tropic.checked q3 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 1))) 43 rfl rfl
   have q79 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q3 q17 17 _ 43 rfl rfl) (Tropic.Op.maxX q3 q15 q13)
   have q82 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q3 q17 25 _ 43 rfl rfl) (@Tropic.Op.maxX q3 _ q13)
   have q84 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q3 q17 21 _ 43 rfl rfl) (Tropic.Op.maxX q3 q16 q13)
   have q96 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl)
   have q97 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q96)
   have q98 := Tropic.spot_intro q3 q17 2 (Scale.v σ) 43 rfl rfl
   have q100 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q96)
   have q103 := fun (q101 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q101)
   have q111 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q19)
   have q120 := fun (q1 : ¬Budget a σ b (f + g) (c + e)) => have q50 := (fun (q48 : ¬Tropic.Cmp q3 (Scale.v σ) q5 q12) => q1 (@And.intro _ _ (@And.left _ _ k) (@Iff.mpr _ _ (@Iff.refl _) q48)) :); have q51 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q53 := (fun (q43 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q12 q11)) => have q46 := (Tropic.Lin.ofGood _ _ false q12 false _ _
     (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) (Tropic.Op.maxComp q3 q11 q13 q43) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q45 (Tropic.Pack.spot (Nat.pow 43 7)) q46 :);
     (Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7))
     (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 0
     (@Tropic.checked q3 q17 _ 43 rfl rfl) q51 :) :); have q54 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q53) :); have q55 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q3 q17 13 _ 43 rfl rfl) q54 :);
     have q59 := (fun (q57 : Tropic.Good q3 false false q14) => Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7))))
     (@Tropic.Lin.plus q3 q17 _ q12 _ q44 _ (@Tropic.Lin.plus q3 q17 _ q12 _ q45 _ (@Tropic.Lin.ofGood q3 q17 _ q12 _ q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q57))) 0 (@Tropic.checked q3 q17 _ 43 rfl rfl) q51 :);
     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q3
     (Scale.v σ)) :); have q67 := (fun (q62 : ¬Tropic.Cmp q3 q21 q12 q14) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 43 14)) q45 (Tropic.Pack.spot (Nat.pow 43 7)) q63 :); (Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
     (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q64) 0 q65 q51 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl)
     (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q3 (Scale.v σ)) :); have q71 := (fun (q56 : Tropic.Promo q3 true q14 (max q15 0)) => have q60 := (Tropic.Step.cmp_link _ q21 _ _ (@Tropic.Step.promo_cmp q3 q14 _ _ q56) q59 :);
     have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q17 _ q21 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q3 q14 _ _ q56) q59
     (@Tropic.Mag.twoMark q3 _)) _ q68 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q60 _
     (Tropic.Mag.plus _ _ _ _ q61 _ q69) (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 18 _ 43 rfl rfl) q71 :);
     have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q72 :); have q77 := (fun (q74 : Tropic.Promo q3 true q14 (max q16 0)) =>
     have q75 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q3 q17 _ _ (@Tropic.Mag.weak q3 q17 _ q21 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) _ _ (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl)
     (@Tropic.Step.promo_cmp q3 q14 _ _ q74) q59 (Tropic.Mag.twoMark q3 (Scale.v σ))) _ q68) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ k)) (@Tropic.Step.cmp_link q3 q21 q14 _ (@Tropic.Step.promo_cmp q3 q14 _ _ q74) q59) _ q75 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :);
     have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q17 22 _ 43 rfl rfl) q77 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 17)) q79 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 22))) q78 :); have q92 := (fun (q87 : Tropic.Good q3 true true q14) => have q88 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q3 q11 q13) q87 :); have q89 := (Tropic.Lin.ofGood _ _ false q12 false _ _
     (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q45 (Tropic.Pack.spot (Nat.pow 43 7)) q89 :); (Tropic.Lin.finish q3 q17 false q12 false (Tropic.Pack.spot
     (Nat.pow 43 6)) (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q90) 0 q65 q51 :) :); have q94 := (fun
     (q29 : ¬Tropic.Promo q3 true q14 q10) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) q29 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q81
     (Tropic.Pack.spot (Nat.pow 43 25)) q82 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 21)) q84 _ q83 :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q42 _ q73) _
     (Tropic.Lin.plus _ _ _ _ _ q80 _ q85) :); (Tropic.Lin.finish q3 q17 true q14 true (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot
     (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
     (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))))))))
     (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.spot (Nat.pow 43 25)))))) q86 0
     (@Tropic.checked q3 q17 _ 43 rfl rfl) q92 :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q109 := (fun (q99 : Tropic.Cmp q3 q21 q7 q5) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) q99 q103 (Tropic.Mag.twoMark q3 q4) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q100 _ q104) (@Tropic.checked q3 q17 _ 43 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl)
     (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q3 q17 q4 _ (@Tropic.Mag.weak q3 q17 q4 q21 q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q10 _
     (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) q95 q59 (Tropic.Mag.twoMark q3 q4)) _ (@Tropic.Mag.weak q3 q17 q4 q21 q12 _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) q14 _ (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl)
     (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q3 q4))) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) q26
     (Tropic.Step.cmp_link _ q21 _ _ q95 q59) _ q107 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.cost_ub _ _ q109) q103 :);
     have q112 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) (@And.left _ _ k) q110 q111 :); have q113 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _ _ q98
     (Tropic.Step.cost_ub _ _ q109) q103 (Tropic.Mag.twoMark q3 q19) :); have q114 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) :); have q115 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q3 q17 0 q7 43 rfl rfl) _ q114 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl)
     (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q26) q115 :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.plus q3 q17 q19 _ (@Tropic.Mag.weak q3 q17 q19 q21 q14 _
     (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) q10 _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) q95 q59 (Tropic.Mag.twoMark q3 q19)) _ (@Tropic.Mag.weak q3 q17 q19 q21 q12 _ (Tropic.spot_intro q3 q17 6 q12 43 rfl rfl) q14 _
     (Tropic.spot_intro q3 q17 7 q14 43 rfl rfl) (Classical.byContradiction q67) q51 (Tropic.Mag.twoMark q3 q19))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q17 5 q10 43 rfl rfl) _ _
     (Tropic.spot_intro q3 q17 1 q5 43 rfl rfl) q26 (Tropic.Step.cmp_link _ q21 _ _ q95 q59) _ q117 (@Tropic.checked q3 q17 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q118) :)
   exact Classical.byContradiction q120)

theorem Budget.neg (h : a.Budget σ b f c) : a.Budget σ b (-f) c := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v t.h
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) q4 q5) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q7 := Tropic.Step.cost q3 (Scale.v σ)
   let q8 := Scale.R.val (Bundle.pole a b (-f))
   let q9 := Scale.R.val (Bundle.pole a b f)
   let q10 := q8 - q9
   let q11 := max (q8 - c) 0
   let q12 := Tropic.Step.zero q3
   let q13 := Tropic.Op.sub q3 q11 q12
   let q14 := q9 - c
   let q15 : (Tropic.Basis q3) := { base := 25, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q5) (Tropic.fork q3 2 (fun h => Scale.v σ) fun h => q4)) (Tropic.fork q3 5
                                      (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q4) fun h => q10) (Tropic.fork q3 6 (fun h => q11) fun h => q13))) (Tropic.fork q3 11 (Tropic.fork q3 9 (Tropic.fork q3 8 (fun h => q8 - c) fun h => c)
     (Tropic.fork q3 10 (fun h => q8) fun h => Tropic.Op.sub q3 q11 (q8 - c))) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => q12) fun h => q14) (Tropic.fork q3 14 (fun h => q9) (Tropic.fork q3 15 (fun h => Tropic.Op.sub q3
     (max q14 0) q14) fun h => max q14 0)))) }
   have q16 := Tropic.spot_intro q3 q15 4 (Tropic.Step.cost q3 q4) 25 rfl rfl
   let q17 := Tropic.Mag.join q3 (Scale.v t.r) q4
   have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q17)
   let q19 := Tropic.Step.two q3
   have q20 := Tropic.Mag.weak q3 q15 q17 q19 q4 (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q3 q15 3 q4 25 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 25 4)) q16 (Tropic.Step.cost_lb q3 q4)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 q17)
   have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q16 q18) _ q20
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q5 25 rfl rfl))) _ q21
   have q23 := @pole_neg _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f (Roof.fast t)
   have q24 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q10) (@Iff.refl _) q23
   have q25 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 3 q4 25 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q24) _ q22 q25
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q15 8 _ 25 rfl rfl) q11 _ (@Tropic.spot_intro q3 q15 6 q11 25 rfl rfl)
     (@Tropic.Op.subRow q3 q11 _)) _ (@Tropic.Lin.rzNeg q3 q15 _ (@Tropic.Lin.radd q3 q15 q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) q12 _ (@Tropic.spot_intro q3 q15 12 q12 25 rfl rfl) q11 _
     (@Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (@Tropic.Op.subRow q3 q11 q12)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q15 _ (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 8 _ 25 rfl rfl) c _ (@Tropic.spot_intro q3 q15 9 c 25 rfl rfl) q8 _ (@Tropic.spot_intro q3 q15 10 q8 25 rfl rfl)
     (@Tropic.Op.subRow q3 q8 c))) _ q28
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q15 13 q14 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 9 c 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 14 q9 25 rfl rfl) (Tropic.Op.subRow q3 q9 c)
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q15 5 q10 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 14 q9 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 10 q8 25 rfl rfl) (Tropic.Op.subRow q3 q8 q9)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q15 _ (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 15 _ 25 rfl rfl) q14 _ (Tropic.spot_intro q3 q15 13 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q15 16 _ 25 rfl rfl)
     (@Tropic.Op.subRow q3 _ q14))) _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32)
   have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
   have q35 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q3 q15 12 q12 25 rfl rfl) q34
   have q37 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q3 q15 _ (@Tropic.Lin.radd q3 q15 q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) q12 _ (Tropic.spot_intro q3 q15 12 q12 25 rfl rfl) q11 _
     (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (@Tropic.Op.subRow q3 q11 q12)))
   have q38 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q3 q15 12 q12 25 rfl rfl) rfl
   have q60 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 6)) 1))) 25 rfl rfl
   have q69 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q3 q15 15 _ 25 rfl rfl) (Tropic.Op.maxX q3 q14 q12)
   have q81 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl)
   have q82 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q81)
   have q83 := Tropic.spot_intro q3 q15 2 (Scale.v σ) 25 rfl rfl
   have q85 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q81)
   have q88 := fun (q86 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
   have q96 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q17)
   have q105 := fun (q1 : ¬Budget a σ b (-f) c) => have q43 := (fun (q41 : ¬Tropic.Cmp q3 (Scale.v σ) q5 q11) => q1 (@And.intro _ _ (@And.left _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q41)) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q46 := (fun (q36 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q11 (q8 - c))) => have q39 := (Tropic.Lin.ofGood _ _ false q11 false _ _
     (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) (@Tropic.Op.maxComp q3 _ q12 q36) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q38 (Tropic.Pack.spot (Nat.pow 25 7)) q39 :);
     (Tropic.Lin.finish q3 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0
     (@Tropic.checked q3 q15 _ 25 rfl rfl) q44 :) :); have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q3 q15 11 _ 25 rfl rfl) q47 :);
     have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q33) _ q49 :);
     have q54 := (fun (q52 : Tropic.Good q3 false false q13) => Tropic.Lin.finish q3 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 7))))
     (@Tropic.Lin.plus q3 q15 _ q11 _ q37 _ (@Tropic.Lin.plus q3 q15 _ q11 _ q38 _ (@Tropic.Lin.ofGood q3 q15 _ q11 _ q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) q52))) 0 (@Tropic.checked q3 q15 _ 25 rfl rfl) q44 :);
     have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q3
     (Scale.v σ)) :); have q62 := (fun (q57 : ¬Tropic.Cmp q3 q19 q11 q13) => have q58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 25 12)) q38 (Tropic.Pack.spot (Nat.pow 25 7)) q58 :); (Tropic.Lin.finish q3 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot
     (Nat.pow 25 7)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q59) 0 q60 q44 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl)
     (Classical.byContradiction q62) q44 (Tropic.Mag.twoMark q3 (Scale.v σ)) :); have q66 := (fun (q51 : Tropic.Promo q3 true q13 (max q14 0)) => have q55 := (Tropic.Step.cmp_link _ q19 _ _ (@Tropic.Step.promo_cmp q3 q13 _ _ q51) q54 :);
     have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q15 _ q19 q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q3 q15 16 _ 25 rfl rfl) (@Tropic.Step.promo_cmp q3 q13 _ _ q51) q54
     (@Tropic.Mag.twoMark q3 _)) _ q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q15 16 _ 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q55 _
     (Tropic.Mag.plus _ _ _ _ q56 _ q64) (@Tropic.checked q3 q15 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q15 16 _ 25 rfl rfl) q66 :); have q77 := (fun
     (q72 : Tropic.Good q3 true true q13) => have q73 := (Tropic.Step.sign_zero _ q13 (@Tropic.Op.maxY q3 _ q12) q72 :); have q74 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) q73 :);
     have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q38 (Tropic.Pack.spot (Nat.pow 25 7)) q74 :); (Tropic.Lin.finish q3 q15 false q11 false (Tropic.Pack.spot (Nat.pow 25 6))
     (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q75) 0 q60 q44 :) :); have q79 := (fun (q27 : ¬Tropic.Promo q3 true q13 q10) =>
     have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q15 5 q10 25 rfl rfl) q27 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 15)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q68 :);
     have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) q67 _ q70 :); (Tropic.Lin.finish q3 q15 true q13 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13))
     (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q71) 0 (@Tropic.checked q3 q15 _ 25 rfl rfl) q77 :) :); have q80 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79) :);
     have q94 := (fun (q84 : Tropic.Cmp q3 q19 q7 q5) => have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) q84 q88 (Tropic.Mag.twoMark q3 q4) :);
     have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q7 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q85 _ q89) (@Tropic.checked q3 q15 _ 25 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q24) q90 :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q3 q15 q4 _
     (@Tropic.Mag.weak q3 q15 q4 q19 q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) q10 _ (Tropic.spot_intro q3 q15 5 q10 25 rfl rfl) q80 q54 (Tropic.Mag.twoMark q3 q4)) _ (@Tropic.Mag.weak q3 q15 q4 q19 q11 _
     (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) (Classical.byContradiction q62) q44 (Tropic.Mag.twoMark q3 q4))) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q3 q15 5 q10 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) q24 (Tropic.Step.cmp_link _ q19 _ _ q80 q54) _ q92 (@Tropic.checked q3 q15 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
     have q95 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_ub _ _ q94) q88 :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ q83 _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) (@And.left _ _ h) q95 q96 :);
     have q98 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q3 q15 0 q7 25 rfl rfl) _ _ q83 (Tropic.Step.cost_ub _ _ q94) q88 (Tropic.Mag.twoMark q3 q17) :); have q99 := (Tropic.Mag.plus _ _ _ _ q82 _
     (Tropic.Mag.plus _ _ _ _ q97 _ q98) :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q7 25 rfl rfl) _ q99 (@Tropic.checked q3 q15 _ 25 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q24) q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ q101 _
     (@Tropic.Mag.plus q3 q15 q17 _ (@Tropic.Mag.weak q3 q15 q17 q19 q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) q10 _ (Tropic.spot_intro q3 q15 5 q10 25 rfl rfl) q80 q54 (Tropic.Mag.twoMark q3 q17)) _
     (@Tropic.Mag.weak q3 q15 q17 q19 q11 _ (Tropic.spot_intro q3 q15 6 q11 25 rfl rfl) q13 _ (Tropic.spot_intro q3 q15 7 q13 25 rfl rfl) (Classical.byContradiction q62) q44 (Tropic.Mag.twoMark q3 q17))) :);
     have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 5 q10 25 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q5 25 rfl rfl) q24 (Tropic.Step.cmp_link _ q19 _ _ q80 q54) _ q102 (@Tropic.checked q3 q15 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q103) :)
   exact Classical.byContradiction q105)

theorem Budget.prod {R : C.Obj} {R' : HPrime → H.Obj} {r : W.Bundle R R'}
    {g : Z ⟶ₕ R} (h : a.Budget σ b f c) (k : d.Budget σ r g e) :
    (a ×ᵥ d).Budget σ (b ×ᵥ r) (f.prod g) (c+e) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Scale.v t.h
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v t.r) q4 q5) (@Iff.refl _) (And.left (And.right (@Roof.gaps G t)))
   let q7 := Tropic.Step.cost q3 (Scale.v σ)
   let q8 := Scale.R.val (Bundle.pole (Bundle.prod a d) (Bundle.prod b r) (Hom.prod f g))
   let q9 := Scale.R.val (Bundle.pole a b f)
   let q10 := Scale.R.val (Bundle.pole d r g)
   let q11 := q8 - (q9 + q10)
   let q12 := q8 - (c + e)
   let q13 := max q12 0
   let q14 := Tropic.Step.zero q3
   let q15 := Tropic.Op.sub q3 q13 q14
   let q16 := q9 - c
   let q17 := q10 - e
   let q18 : (Tropic.Basis q3) := { base := 39, env := Tropic.fork q3 11 (Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q7) (Tropic.fork q3 1 (fun h => q5) fun h => Scale.v σ)) (Tropic.fork q3 3 (fun h => q4)
                                      (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q4) fun h => q11))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q13) (Tropic.fork q3 7 (fun h => q15) fun h => c)) (Tropic.fork q3 9 (fun h => e)
                                      (Tropic.fork q3 10 (fun h => c + e) fun h => q12)))) (Tropic.fork q3 17 (Tropic.fork q3 14 (Tropic.fork q3 12 (fun h => q8) (Tropic.fork q3 13 (fun h => Tropic.Op.sub q3 q13 q12) fun h => q14))
     (Tropic.fork q3 15 (fun h => q16) (Tropic.fork q3 16 (fun h => q9) fun h => Tropic.Op.sub q3 (max q16 0) q16))) (Tropic.fork q3 20 (Tropic.fork q3 18 (fun h => max q16 0) (Tropic.fork q3 19 (fun h => q17) fun h => q10))
     (Tropic.fork q3 21 (fun h => Tropic.Op.sub q3 (max q17 0) q17) (Tropic.fork q3 22 (fun h => max q17 0) fun h => q9 + q10)))) }
   have q19 := Tropic.spot_intro q3 q18 4 (Tropic.Step.cost q3 q4) 39 rfl rfl
   let q20 := Tropic.Mag.join q3 (Scale.v t.r) q4
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q20)
   let q22 := Tropic.Step.two q3
   have q23 := Tropic.Mag.weak q3 q18 q20 q22 q4 (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.spot_intro q3 q18 3 q4 39 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 39 4)) q19 (Tropic.Step.cost_lb q3 q4)
     (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q3 q20)
   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q21) _ q23
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q5 39 rfl rfl))) _ q24
   have q26 := @pole_prod _ _ _ _ _ _ _ X Y Z R X' Y' Z' R' a b d r qi1 qi2 f g (Roof.fast t)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q11) (@Iff.refl _) q26
   have q28 := Tropic.checked q3 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))))) 39 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 3 q4 39 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q27) _ q25 q28
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 c _ (@Tropic.spot_intro q3 q18 8 c 39 rfl rfl) e _ (@Tropic.spot_intro q3 q18 9 e 39 rfl rfl) _ _
     (@Tropic.spot_intro q3 q18 10 _ 39 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q12 _ (@Tropic.spot_intro q3 q18 11 q12 39 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 10 _ 39 rfl rfl) q8 _
     (@Tropic.spot_intro q3 q18 12 q8 39 rfl rfl) (@Tropic.Op.subRow q3 q8 _)))
   have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q18 15 q16 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 8 c 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 16 q9 39 rfl rfl) (Tropic.Op.subRow q3 q9 c)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) q14 _ (@Tropic.spot_intro q3 q18 14 q14 39 rfl rfl) q13 _
     (@Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (@Tropic.Op.subRow q3 q13 q14))) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 13 _ 39 rfl rfl) q12 _ (@Tropic.spot_intro q3 q18 11 q12 39 rfl rfl) q13 _ (@Tropic.spot_intro q3 q18 6 q13 39 rfl rfl)
     (@Tropic.Op.subRow q3 q13 q12)) _ q33
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q18 19 q17 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 9 e 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 20 q10 39 rfl rfl) (Tropic.Op.subRow q3 q10 e)
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 17 _ 39 rfl rfl) q16 _ (Tropic.spot_intro q3 q18 15 q16 39 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 18 _ 39 rfl rfl)
     (@Tropic.Op.subRow q3 _ q16))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 _ _ (@Tropic.spot_intro q3 q18 21 _ 39 rfl rfl) q17 _ (Tropic.spot_intro q3 q18 19 q17 39 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 22 _ 39 rfl rfl)
     (@Tropic.Op.subRow q3 _ q17))) _ (@Tropic.Lin.rzPlus q3 q18 _ (@Tropic.Lin.radd q3 q18 q9 _ (Tropic.spot_intro q3 q18 16 q9 39 rfl rfl) q10 _ (Tropic.spot_intro q3 q18 20 q10 39 rfl rfl) _ _
     (@Tropic.spot_intro q3 q18 23 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q3 q18 q11 _ (Tropic.spot_intro q3 q18 5 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 23 _ 39 rfl rfl) q8 _ (@Tropic.spot_intro q3 q18 12 q8 39 rfl rfl)
     (@Tropic.Op.subRow q3 q8 _)))
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
   have q39 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q14)
   have q40 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q3 q18 14 q14 39 rfl rfl) q39
   have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q38) (Tropic.Pack.spot (Nat.pow 39 14)) q40
   have q43 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q3 q18 _ (@Tropic.Lin.radd q3 q18 q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) q14 _ (Tropic.spot_intro q3 q18 14 q14 39 rfl rfl) q13 _
     (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (@Tropic.Op.subRow q3 q13 q14)))
   have q44 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q3 q18 14 q14 39 rfl rfl) rfl
   have q64 := Tropic.checked q3 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 1))) 39 rfl rfl
   have q78 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 17 _ 39 rfl rfl) (Tropic.Op.maxX q3 q16 q14)
   have q81 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q3 q18 21 _ 39 rfl rfl) (Tropic.Op.maxX q3 q17 q14)
   have q93 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl)
   have q94 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q93)
   have q95 := Tropic.spot_intro q3 q18 2 (Scale.v σ) 39 rfl rfl
   have q97 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q93)
   have q100 := fun (q98 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q98)
   have q108 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q20)
   have q117 := fun (q1 : ¬Budget (Bundle.prod a d) σ (Bundle.prod b r) (Hom.prod f g) (c + e)) => have q49 := (fun (q47 : ¬Tropic.Cmp q3 (Scale.v σ) q5 q13) => q1 (@And.intro _ _ (@And.left _ _ k) (@Iff.mpr _ _ (@Iff.refl _) q47)) :);
     have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q52 := (fun (q42 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q13 q12)) =>
     have q45 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) (Tropic.Op.maxComp q3 q12 q14 q42) :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 14)) q44 (Tropic.Pack.spot
     (Nat.pow 39 7)) q45 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0
     (@Tropic.checked q3 q18 _ 39 rfl rfl) q50 :) :); have q53 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q52) :); have q54 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q3 q18 13 _ 39 rfl rfl) q53 :);
     have q58 := (fun (q56 : Tropic.Good q3 false false q15) => Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 7))))
     (@Tropic.Lin.plus q3 q18 _ q13 _ q43 _ (@Tropic.Lin.plus q3 q18 _ q13 _ q44 _ (@Tropic.Lin.ofGood q3 q18 _ q13 _ q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) q56))) 0 (@Tropic.checked q3 q18 _ 39 rfl rfl) q50 :);
     have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q3
     (Scale.v σ)) :); have q66 := (fun (q61 : ¬Tropic.Cmp q3 q22 q13 q15) => have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 39 14)) q44 (Tropic.Pack.spot (Nat.pow 39 7)) q62 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot
     (Nat.pow 39 7)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q63) 0 q64 q50 :) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl)
     (Classical.byContradiction q66) q50 (Tropic.Mag.twoMark q3 (Scale.v σ)) :); have q70 := (fun (q55 : Tropic.Promo q3 true q15 (max q16 0)) => have q59 := (Tropic.Step.cmp_link _ q22 _ _ (@Tropic.Step.promo_cmp q3 q15 _ _ q55) q58 :);
     have q68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q18 _ q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 18 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q3 q15 _ _ q55) q58
     (@Tropic.Mag.twoMark q3 _)) _ q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 18 _ 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ h)) q59 _
     (Tropic.Mag.plus _ _ _ _ q60 _ q68) (@Tropic.checked q3 q18 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 18 _ 39 rfl rfl) q70 :);
     have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) q71 :); have q76 := (fun (q73 : Tropic.Promo q3 true q15 (max q17 0)) =>
     have q74 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q3 q18 _ _ (@Tropic.Mag.weak q3 q18 _ q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) _ _ (@Tropic.spot_intro q3 q18 22 _ 39 rfl rfl)
     (@Tropic.Step.promo_cmp q3 q15 _ _ q73) q58 (Tropic.Mag.twoMark q3 (Scale.v σ))) _ q67) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 22 _ 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ k)) (@Tropic.Step.cmp_link q3 q22 q15 _ (@Tropic.Step.promo_cmp q3 q15 _ _ q73) q58) _ q74 (@Tropic.checked q3 q18 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :);
     have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q3 q18 22 _ 39 rfl rfl) q76 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 17)) q78 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 22))) q77 :); have q89 := (fun (q84 : Tropic.Good q3 true true q15) => have q85 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q3 q12 q14) q84 :); have q86 := (Tropic.Lin.ofGood _ _ false q13 false _ _
     (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 14)) q44 (Tropic.Pack.spot (Nat.pow 39 7)) q86 :); (Tropic.Lin.finish q3 q18 false q13 false (Tropic.Pack.spot
     (Nat.pow 39 6)) (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q87) 0 q64 q50 :) :); have q91 := (fun
     (q30 : ¬Tropic.Promo q3 true q15 q11) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 39 rfl rfl) q30 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 21)) q81 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 5))) q80 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q41 _ q72) _ (Tropic.Lin.plus _ _ _ _ _ q79 _ q82) :); (Tropic.Lin.finish q3 q18 true q15 true (Tropic.Pack.spot
     (Nat.pow 39 7)) (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot
     (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))))) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))))) q83 0 (@Tropic.checked q3 q18 _ 39 rfl rfl) q89 :) :); have q92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91) :); have q106 := (fun
     (q96 : Tropic.Cmp q3 q22 q7 q5) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 0 q7 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) q96 q100 (Tropic.Mag.twoMark q3 q4) :);
     have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q18 0 q7 39 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q97 _ q101) (@Tropic.checked q3 q18 _ 39 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q27) q102 :); have q104 := (Tropic.Mag.plus _ _ _ _ q103 _
     (@Tropic.Mag.plus q3 q18 q4 _ (@Tropic.Mag.weak q3 q18 q4 q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) q11 _ (Tropic.spot_intro q3 q18 5 q11 39 rfl rfl) q92 q58 (Tropic.Mag.twoMark q3 q4)) _
     (@Tropic.Mag.weak q3 q18 q4 q22 q13 _ (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) (Classical.byContradiction q66) q50 (Tropic.Mag.twoMark q3 q4))) :);
     have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) q27 (Tropic.Step.cmp_link _ q22 _ _ q92 q58) _ q104 (@Tropic.checked q3 q18 _ 39 rfl rfl) :);
     (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_ub _ _ q106) q100 :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ q95 _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl)
     (@And.left _ _ k) q107 q108 :); have q110 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q3 q18 0 q7 39 rfl rfl) _ _ q95 (Tropic.Step.cost_ub _ _ q106) q100 (Tropic.Mag.twoMark q3 q20) :);
     have q111 := (Tropic.Mag.plus _ _ _ _ q94 _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) :); have q112 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q18 0 q7 39 rfl rfl) _ q111 (@Tropic.checked q3 q18 _ 39 rfl rfl) :);
     have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q27) q112 :);
     have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.plus q3 q18 q20 _ (@Tropic.Mag.weak q3 q18 q20 q22 q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) q11 _ (Tropic.spot_intro q3 q18 5 q11 39 rfl rfl) q92 q58
     (Tropic.Mag.twoMark q3 q20)) _ (@Tropic.Mag.weak q3 q18 q20 q22 q13 _ (Tropic.spot_intro q3 q18 6 q13 39 rfl rfl) q15 _ (Tropic.spot_intro q3 q18 7 q15 39 rfl rfl) (Classical.byContradiction q66) q50 (Tropic.Mag.twoMark q3 q20))) :);
     have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q18 5 q11 39 rfl rfl) _ _ (Tropic.spot_intro q3 q18 1 q5 39 rfl rfl) q27 (Tropic.Step.cmp_link _ q22 _ _ q92 q58) _ q114 (@Tropic.checked q3 q18 _ 39 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q115) :)
   exact Classical.byContradiction q117)

end Curve.Bundle

namespace Curve.Bundle

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  [C.Compact] [W.Graded]
  {X Y : C.Obj} {X' Y' X₀ Y₀ : HPrime → H.Obj}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {f : X ⟶ₕ Y} {c : ℝˢ}

theorem Budget.afford (h : a.Budget σ b f c) (hc : t.r.Mod c) :
    t.r.Mod (a.pole b f) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (Bundle.pole a b f)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := max (q2 - c) 0
   let q7 := Tropic.Op.sub q5 q6 (q2 - c)
   let q8 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => max (0 - q2) 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => q7) fun h =>
                                     q2 - c))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => c) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (Tropic.Step.zero q5))) (Tropic.fork q5 8 (fun h => Tropic.Step.zero q5)
     (Tropic.fork q5 9 (fun h => 0 - q2) fun h => Tropic.Op.sub q5 (max (0 - q2) 0) (0 - q2)))) }
   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 4 (q2 - c) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q8 5 c 21 rfl rfl) _ _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 c)
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q8 4 (q2 - c) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q8 6 q6 21 rfl rfl) (Tropic.Op.subRow q5 q6 (q2 - c))
   have q11 := Tropic.Lin.rzPlus _ _ _ q9 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 9 _ 21 rfl rfl) q2 _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 8 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _
     (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 9 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 0 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 8 _ 21 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 6 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 _)) _ q12
   have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q13)
   let q17 := Tropic.Step.two q5
   have q18 := Tropic.spot_intro q5 q8 1 (Tropic.Step.one q5) 21 rfl rfl
   have q22 := @pole_nonneg _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f (Roof.fast t)
   have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) (max (0 - q2) 0)) (@Iff.refl _) q22
   have q24 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v σ) (Tropic.Step.one q5) q6) (@Iff.refl _) (@And.right _ _ h)
   have q34 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q49 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q8 10 _ 21 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q51 := Tropic.spot_intro q5 q8 7 (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) 21 rfl rfl
   have q64 := Tropic.spot_intro q5 q8 0 (max (0 - q2) 0) 21 rfl rfl
   have q65 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q67 := fun (q1 : ¬Scale.Mod t.r q2) => have q19 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q26 := (fun (q16 : Tropic.Cmp q5 q17 q2 c) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q8 5 c 21 rfl rfl) _ _ q18 hc (Tropic.Step.cmp_link _ _ _ _ q16 q19) (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) _ _
     (Tropic.spot_intro q5 q8 5 c 21 rfl rfl) q16 q19 (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q23) _
     (Tropic.Mag.plus _ _ _ _ q20 _ q21) q24 :); (Tropic.Mag.finish _ _ q25 :) :); have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q8 5 c 21 rfl rfl) q26 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q8 _ q2 _ (@Tropic.Lin.rzPlus q5 q8 _ (@Tropic.Lin.rzNeg q5 q8 _ q9) _ q10)) (Tropic.Pack.spot (Nat.pow 21 5)) q28 :); have q32 := (Tropic.Mag.strong _ _ (Scale.v σ) _ _ _ q18 _ _
     (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q23) :); have q36 := (fun (q30 : Tropic.Cmp q5 q17 q2 q6) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) _ _
     (Tropic.spot_intro q5 q8 6 q6 21 rfl rfl) q30 q19 (Tropic.Mag.twoMark q5 (Scale.v σ)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q8 6 q6 21 rfl rfl) _ _ q18 q31 (Tropic.Step.cmp_link _ _ _ _ q30 q19) _
     (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q8 6 q6 21 rfl rfl) q36 :); have q41 := (fun (q27 : ¬Tropic.Cmp q5 q17 q2 q7) =>
     have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q8 3 q7 21 rfl rfl) q27 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q37 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))) q38 :); (Tropic.Lin.finish q5 q8 false q2 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
     (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))
     (Tropic.Lin.plus _ _ _ _ _ q29 _ q39) 0 (@Tropic.checked q5 q8 _ 21 rfl rfl) q19 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q19 :); have q45 := (fun (q15 : Tropic.Promo q5 true q7 c) =>
     have q43 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q15) q42 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q8 5 c 21 rfl rfl) _ _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) q26 q43 _
     (@Tropic.Mag.plus q5 q8 q17 _ (@Tropic.Mag.weak q5 q8 q17 q17 q2 _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q8 3 q7 21 rfl rfl) (Classical.byContradiction q41) q19 (@Tropic.Mag.rootMark q5 q17)) _
     (@Tropic.Mag.weak q5 q8 q17 q17 q7 _ (Tropic.spot_intro q5 q8 3 q7 21 rfl rfl) c _ (Tropic.spot_intro q5 q8 5 c 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q15) q42 (@Tropic.Mag.rootMark q5 q17)))
     (@Tropic.checked q5 q8 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q8 5 c 21 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 5))) q46 :); have q52 := (Tropic.Op.maxComp q5 (q2 - c) (Tropic.Step.zero q5) q42 :); have q53 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q6 (Tropic.Step.zero q5)) true q52 :); have q58 := (fun
     (q55 : Tropic.Good q5 true true q7) => have q56 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q5 (q2 - c) (Tropic.Step.zero q5)) q55 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q19 q56 :) :); have q60 := (fun
     (q3 : ¬Tropic.Promo q5 true q7 (max (0 - q2) 0)) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q8 0 _ 21 rfl rfl) q3 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0))) q48 (Tropic.Pack.spot (Nat.pow 21 10)) q49 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q51 q53) _ q50 :);
     (Tropic.Lin.finish q5 q8 true q7 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q5 _ 3 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
     (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q54) 0 (@Tropic.checked q5 q8 _ 21 rfl rfl) q58 :) :);
     have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q62 := (Tropic.Mag.strong _ _ (Scale.v t.h) _ _ _ q18 _ _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q23) :);
     have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q5 q8 _ _ (@Tropic.Mag.weak q5 q8 _ q17 q2 _ (Tropic.spot_intro q5 q8 2 q2 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q8 3 q7 21 rfl rfl) (Classical.byContradiction q41) q19
     (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q8 _ q17 q7 _ (Tropic.spot_intro q5 q8 3 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q8 0 _ 21 rfl rfl) q61 q42 (@Tropic.Mag.twoMark q5 _))) :);
     have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ q18 q23 (Tropic.Step.cmp_link _ q17 _ _ q61 q42) _ q63 q65 :); (Tropic.Mag.finish _ _ q66 :)
   exact Classical.byContradiction q67)

omit [C.Compact] [W.Graded] in
theorem Shrink.budget {i} (h : a.Shrink a₀ i) (hs : σ ≤ t.r) :
    a₀.Budget σ a (Hom.id _) 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (pole a₀ a (Hom.id X)) - 0
   let q7 := max q6 0
   let q8 := Tropic.Step.cost q4 (Scale.v σ)
   let q9 := Tropic.Step.one q4
   let q10 := Tropic.Op.sub q4 q7 q6
   let q11 := Tropic.Step.zero q4
   let q12 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q9) (Tropic.fork q4 2 (fun h => Scale.v σ) fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q7)
     fun h => q10) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q7 q11) fun h => q11)) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 5 q10 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q7 7 rfl rfl) (Tropic.Op.subRow q4 q7 q6)
   have q14 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) q9 q6) (@Iff.refl _) (pole_zero h)
   have q23 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 6 _ 7 rfl rfl) q11 _ (@Tropic.spot_intro q4 q12 7 q11 7 rfl rfl) q7 _
     (Tropic.spot_intro q4 q12 4 q7 7 rfl rfl) (@Tropic.Op.subRow q4 q7 q11)))
   have q24 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q4 q12 7 q11 7 rfl rfl) rfl
   have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl)
   have q37 := Tropic.Mag.ofUnit _ _ (Scale.v t.r) _ (Tropic.Mag.negUnit _ _ _ q36)
   have q41 := fun (q39 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q39)
   have q54 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))))) 7 rfl rfl
   have q56 := fun (q1 : ¬Budget a₀ σ a (Hom.id X) 0) => have q19 := (fun (q17 : ¬Tropic.Cmp q4 (Scale.v σ) q9 q7) => q1 (@And.intro _ _ hs (@Iff.mpr _ _ (@Iff.refl _) q17)) :); have q21 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) :); have q28 := (fun (q22 : ¬Tropic.Good q4 false false q10) => have q25 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (@Tropic.spot_intro q4 q12 6 _ 7 rfl rfl)
     (Tropic.Op.maxComp q4 q6 q11 q22) :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 7)) q24 (Tropic.Pack.spot (Nat.pow 7 6)) q25 :); (Tropic.Lin.finish q4 q12 false q7 false (Tropic.Pack.spot (Nat.pow 7 4))
     (Tropic.spot_intro q4 q12 4 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.Pack.spot (Nat.pow 7 6)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) q21 :) :); have q30 := (fun (q16 : Tropic.Cmp q4 q5 q7 q10) =>
     Tropic.Step.cmp_link _ _ _ _ q16 q21 (Classical.byContradiction q28) :); have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 5 q10 7 rfl rfl) q30 :); have q34 := (fun (q2 : ¬Tropic.Cmp q4 q5 q7 q6) =>
     have q15 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 3 q6 7 rfl rfl) q2 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q15 (Tropic.Pack.spot (Nat.pow 7 5)) q31 :);
     (Tropic.Lin.finish q4 q12 false q7 false (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q4 _ 4 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5))
     (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q32) 0
     (@Tropic.checked q4 q12 _ 7 rfl rfl) q21 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q21 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 4 q7 7 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 3 q6 7 rfl rfl) (Classical.byContradiction q34) q21 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :); have q47 := (fun (q38 : Tropic.Cmp q4 q5 q8 q9) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl) q38 q41 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :); have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q8 7 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q37 _ q42) (@Tropic.checked q4 q12 _ 7 rfl rfl) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q7 7 rfl rfl)
     (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) q43 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl) q20 q35 _
     (Tropic.Mag.plus _ _ _ _ q44 _ q45) (@Tropic.checked q4 q12 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.cost_ub _ _ q47) q41 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 2 (Scale.v σ) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl) hs q48 (Tropic.Mag.rootMark q4 (Scale.v t.r)) :); have q50 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q12 0 q8 7 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 2 (Scale.v σ) 7 rfl rfl) (Tropic.Step.cost_ub _ _ q47) q41 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :); have q51 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) :);
     have q52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q8 7 rfl rfl) _ q51 (@Tropic.checked q4 q12 _ 7 rfl rfl) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 4 q7 7 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) q52 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 q6 7 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 1 q9 7 rfl rfl) q20 q35 _ (Tropic.Mag.plus _ _ _ _ q53 _ q45) q54 :); (Tropic.Mag.finish _ _ q55 :)
   exact Classical.byContradiction q56)

/-- Expand the source model and shrink the target model,
provided the map still specialises everywhere. -/
theorem Budget.refine {i j} (h : a₀.Budget σ b f c) (hc : t.r.Mod c)
    (r : a.Shrink a₀ i) (s : b.Shrink b₀ j)
    (k : ∀ p, p ∈ t.pays → ∃ g, a.Spec b₀ p f g) :
    a.Budget σ b₀ f c := by
  have w (p) (hp : p ∈ t.pays) : ∃ g, a.Spec b p f g := by
    obtain ⟨_,spec⟩ := k p hp
    have t := (s.spec hp).comp spec
    rw [Hom.id_comp] at t
    exact ⟨_,t⟩
  have v (p) (hp : p ∈ t.pays) : ∃ g, a₀.Spec b p f g := by
    obtain ⟨_,spec⟩ := w p hp
    have t := spec.comp (r.spec hp)
    rw [Hom.comp_id] at t
    exact ⟨_,t⟩
  have pf := (r.mod_pole (.refl b) f).mp (h.afford hc)
  have eq₁ := r.pole_eq (.refl b) f pf (fun p hp => .inl ⟨w p hp,v p hp⟩)
  have eq₂ := (Shrink.refl a).pole_eq s f pf (fun p hp => .inl ⟨w p hp,k p hp⟩)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (Bundle.pole a b₀ f)
   let q6 := q5 - c
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q4
   let q9 := Tropic.Op.sub q4 q7 q8
   let q10 := Scale.R.val (Bundle.pole a₀ b f)
   let q11 := q10 - c
   let q12 := max q11 0
   let q13 := Tropic.Step.one q4
   let q14 := Tropic.Op.sub q4 q7 q6
   let q15 := Tropic.Step.cost q4 (Scale.v σ)
   let q16 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q13) (Tropic.fork q4 2 (fun h => q7) fun h => q9)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                      (fun h => q6) fun h => c) (Tropic.fork q4 6 (fun h => q5) fun h => q14))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q8) fun h => q10 - Scale.R.val (Bundle.pole a b f))
     (Tropic.fork q4 10 (fun h => Scale.R.val (Bundle.pole a b f)) fun h => q10)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q5 - Scale.R.val (Bundle.pole a b f)) fun h => q11) (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 q12 q11)
     (Tropic.fork q4 15 (fun h => q15) fun h => Scale.v σ)))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 7 q14 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Tropic.Op.subRow q4 q7 q6)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 8 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Tropic.Op.subRow q4 q7 q8)
   have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 4 q6 29 rfl rfl) c _ (@Tropic.spot_intro q4 _ 5 c 29 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 6 q5 29 rfl rfl)
     (@Tropic.Op.subRow q4 q5 c))) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 10 _ 29 rfl rfl) q10 _ (@Tropic.spot_intro q4 q16 11 q10 29 rfl rfl)
     (@Tropic.Op.subRow q4 q10 _))) _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 10 _ 29 rfl rfl) q5 _ (@Tropic.spot_intro q4 q16 6 q5 29 rfl rfl) (@Tropic.Op.subRow q4 q5 _))
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 13 q11 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 c 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 11 q10 29 rfl rfl) (Tropic.Op.subRow q4 q10 c)
   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 14 _ 29 rfl rfl) q11 _ (Tropic.spot_intro q4 q16 13 q11 29 rfl rfl) q12 _
     (@Tropic.spot_intro q4 q16 0 q12 29 rfl rfl) (@Tropic.Op.subRow q4 q12 q11)))
   have q24 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
   have q26 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q16 8 q8 29 rfl rfl) q25
   have q28 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q4 q16 8 q8 29 rfl rfl) rfl
   have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v σ) q13 q12) (@Iff.refl _) (@And.right _ _ h)
   let q47 := Tropic.Step.two q4
   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl)
   have q50 := Tropic.Mag.ofUnit _ _ (Scale.v t.r) _ (Tropic.Mag.negUnit _ _ _ q49)
   have q51 := Tropic.spot_intro q4 q16 16 (Scale.v σ) 29 rfl rfl
   have q55 := fun (q53 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
   have q63 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q97 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q4 q16 14 _ 29 rfl rfl) (Tropic.Op.maxX q4 q11 q8)
   have q112 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
   have q114 := fun (q1 : ¬Budget a σ b₀ f c) => have q34 := (fun (q32 : ¬Tropic.Cmp q4 (Scale.v σ) q13 q7) => q1 (@And.intro _ _ (@And.left _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q32)) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q38 := (fun (q27 : ¬Tropic.Good q4 false false q14) => have q29 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl)
     (Tropic.Op.maxComp q4 q6 q8 q27) :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q28 (Tropic.Pack.spot (Nat.pow 29 3)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q7 _
     (Tropic.Lin.rzNeg _ _ _ q18)) _ q30 :); (Tropic.Lin.finish q4 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q31 0
     (@Tropic.checked q4 q16 _ 29 rfl rfl) q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q16 7 q14 29 rfl rfl) q39 :);
     have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q24) _ q41 :);
     have q46 := (fun (q44 : Tropic.Good q4 false false q9) => Tropic.Lin.finish q4 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3))))
     (@Tropic.Lin.plus q4 q16 _ q7 _ (@Tropic.Lin.ofZero q4 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q18)) _ (@Tropic.Lin.plus q4 q16 _ q7 _ q28 _ (@Tropic.Lin.ofGood q4 q16 _ q7 _ q9 _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) q44))) 0
     (@Tropic.checked q4 q16 _ 29 rfl rfl) q36 :); have q65 := (fun (q59 : ¬Tropic.Cmp q4 q47 q7 q9) => have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) q59 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q28 (Tropic.Pack.spot (Nat.pow 29 3)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q18)) _ q61 :);
     (Tropic.Lin.finish q4 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q62 0 q63 q36 :) :);
     have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) (Classical.byContradiction q65) q36 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :); have q77 := (fun
     (q43 : Tropic.Promo q4 false q9 (q10 - Scale.R.val (Bundle.pole a b f))) => have q48 := (Tropic.Step.cmp_link _ q47 _ _ (@Tropic.Step.promo_cmp q4 q9 _ _ q43) q46 :); have q67 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q4 q16 _ q47 q9 _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 9 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q9 _ _ q43) q46 (Tropic.Mag.twoMark q4 (Scale.v t.r))) _ q66 :); have q69 := (fun
     (q52 : Tropic.Cmp q4 q47 q15 q13) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) q52 q55 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :);
     have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q56) (@Tropic.checked q4 q16 _ 29 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) q57 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 q16 9 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) eq₁) q48 _ (Tropic.Mag.plus _ _ _ _ q58 _ q67) (@Tropic.checked q4 q16 _ 29 rfl rfl) :);
     (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.cost_ub _ _ q69) q55 :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) (@And.left _ _ h) q70
     (Tropic.Mag.rootMark q4 (Scale.v t.r)) :); have q72 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) _ _ q51 (Tropic.Step.cost_ub _ _ q69) q55 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :);
     have q73 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) _ q73 (@Tropic.checked q4 q16 _ 29 rfl rfl) :);
     have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) q74 :);
     have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 9 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) eq₁) q48 _ (Tropic.Mag.plus _ _ _ _ q75 _ q67)
     (@Tropic.checked q4 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 9 _ 29 rfl rfl) q77 :); have q93 := (fun (q79 : Tropic.Promo q4 true q9
     (q5 - Scale.R.val (Bundle.pole a b f))) => have q84 := (fun (q80 : Tropic.Cmp q4 q47 q15 q13) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl)
     (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.forceMark q4 q16 _ _ _ (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) _ (@Tropic.Mag.plus q4 q16 _ _ q50 _ (@Tropic.Mag.weak q4 q16 _ q47 q15 _
     (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) q80 q55 (Tropic.Mag.twoMark q4 (Scale.v t.r)))) (@Tropic.checked q4 q16 _ 29 rfl rfl)) :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _
     (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.weak q4 q16 _ q47 q9 _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 12 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q9 _ _ q79) q46 (Tropic.Mag.twoMark q4
     (Scale.v t.r))) _ q66) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) eq₂) (@Tropic.Step.cmp_link q4 q47 q9 _
     (@Tropic.Step.promo_cmp q4 q9 _ _ q79) q46) _ q82 (@Tropic.checked q4 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.cost_ub _ _ q84) q55 :);
     have q86 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) (@And.left _ _ h) q85 (Tropic.Mag.rootMark q4 (Scale.v t.r)) :); have q87 := (Tropic.Mag.weak _ _ _ q47 _ _
     (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) _ _ q51 (Tropic.Step.cost_ub _ _ q84) q55 (Tropic.Mag.twoMark q4 (Scale.v t.r)) :); have q88 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) :);
     have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 15 q15 29 rfl rfl) _ q88 (@Tropic.checked q4 q16 _ 29 rfl rfl) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.weak q4 q16 _ q47 q9 _
     (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 12 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q9 _ _ q79) q46 (Tropic.Mag.twoMark q4 (Scale.v t.r))) _ q66) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 q16 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) eq₂) (@Tropic.Step.cmp_link q4 q47 q9 _ (@Tropic.Step.promo_cmp q4 q9 _ _ q79) q46) _ q91
     (@Tropic.checked q4 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 12 _ 29 rfl rfl) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 29 9)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q94 :); have q106 := (fun (q100 : Tropic.Good q4 true true q9) => have q101 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q4 q6 q8) q100 :);
     have q102 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q28 (Tropic.Pack.spot (Nat.pow 29 3)) q102 :);
     have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q18)) _ q103 :); (Tropic.Lin.finish q4 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q104 0 q63 q36 :) :); have q108 := (fun (q2 : ¬Tropic.Promo q4 true q9 q12) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 29 rfl rfl) q2 :);
     have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q96 (Tropic.Pack.spot (Nat.pow 29 14)) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ q42 _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q98) :);
     (Tropic.Lin.finish q4 q16 true q9 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q4 _ 3 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
     (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot
     (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 14))))) q99 0
     (@Tropic.checked q4 q16 _ 29 rfl rfl) q106 :) :); have q109 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.rootMark q4 (Scale.v σ)) :); have q111 := (Tropic.Mag.plus _ _ _ _ q110 _ (@Tropic.Mag.plus q4 q16 _ _
     (@Tropic.Mag.weak q4 q16 _ q47 q9 _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q16 0 q12 29 rfl rfl) q109 q46 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q16 _ q47 q7 _
     (Tropic.spot_intro q4 q16 2 q7 29 rfl rfl) q9 _ (Tropic.spot_intro q4 q16 3 q9 29 rfl rfl) (Classical.byContradiction q65) q36 (@Tropic.Mag.twoMark q4 _))) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 0 q12 29 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q13 29 rfl rfl) q35 (Tropic.Step.cmp_link _ q47 _ _ q109 q46) _ q111 q112 :); (Tropic.Mag.finish _ _ q113 :)
   exact Classical.byContradiction q114)

end Curve.Bundle

end OAI.NumberTheory.RankCircuits.Square
