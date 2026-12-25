-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.EllipticRank.XTR.Stage.Tactic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Stage
open Classical
variable {X Y : V.Flag} {s : Stage X Y}
variable {A B : V.Flag} {f g : Fn} {a b : V.Sub} {p q : Pred}

theorem Eval.over (h : s.Eval A f) (k : s.Eval B g) :
    s.Val (A.over B) (fun x y => max (f x y - g x y) 0) := by
  rw [Flag.over_eq]
  exact ((h.sup k).tr.sub k.tr).congr _ (by intros; (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 qi2
                                                     let q2 := f qi1 qi2 - g qi1 qi2
                                                     let q3 := max q2 0
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     have q6 := Tropic.Op.subRow q5 (max (f qi1 qi2) (g qi1 qi2)) (f qi1 qi2)
                                                     let q7 := Tropic.Op.sub q5 (max (f qi1 qi2) (g qi1 qi2)) (f qi1 qi2)
                                                     let q8 := Tropic.Op.sub q5 (max (f qi1 qi2) (g qi1 qi2)) (g qi1 qi2)
                                                     let q9 := Tropic.Op.sub q5 q3 q2
                                                     let q10 := Tropic.Step.zero q5
                                                     let q11 := Tropic.Op.sub q5 q8 q3
                                                     let q12 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => f qi1 qi2) (Tropic.fork q5 2 (fun h => max (f qi1 qi2)
                                                                                        (g qi1 qi2)) (Tropic.fork q5 3 (fun h => q8) fun h => g qi1 qi2))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q2) (Tropic.fork q5 6 (fun h => q9)
                                                       fun h => q3)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q3 q10) (Tropic.fork q5 9 (fun h => q10) fun h => q11))) }
                                                     have q13 := Tropic.spot_intro q5 q12 1 (f qi1 qi2) 21 rfl rfl
                                                     have q14 := Tropic.spot_intro q5 q12 2 (max (f qi1 qi2) (g qi1 qi2)) 21 rfl rfl
                                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 21 rfl rfl) _ _ q13 _ _ q14 q6
                                                     have q16 := Tropic.spot_intro q5 q12 4 (g qi1 qi2) 21 rfl rfl
                                                     have q17 := Tropic.Op.subRow q5 (max (f qi1 qi2) (g qi1 qi2)) (g qi1 qi2)
                                                     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) _ _ q16 _ _ q14 q17
                                                     have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 5 q2 21 rfl rfl) _ _ q16 _ _ q13 (Tropic.Op.subRow q5 (f qi1 qi2) (g qi1 qi2))
                                                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q9 _ (@Tropic.spot_intro q5 q12 6 q9 21 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q12 5 q2 21 rfl rfl) q3 _ (@Tropic.spot_intro q5 q12 7 q3 21 rfl rfl) (@Tropic.Op.subRow q5 q3 q2))) _ (@Tropic.Lin.radd q5 q12 _ _
                                                       (@Tropic.spot_intro q5 q12 8 _ 21 rfl rfl) q10 _ (@Tropic.spot_intro q5 q12 9 q10 21 rfl rfl) q3 _ (@Tropic.spot_intro q5 q12 7 q3 21 rfl rfl) (@Tropic.Op.subRow q5 q3 q10))
                                                     have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                                     have q23 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                                                     have q24 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q12 9 q10 21 rfl rfl) q23
                                                     have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q24
                                                     have q27 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 8 _ 21 rfl rfl) q10 _
                                                       (Tropic.spot_intro q5 q12 9 q10 21 rfl rfl) q3 _ (@Tropic.spot_intro q5 q12 7 q3 21 rfl rfl) (@Tropic.Op.subRow q5 q3 q10)) _ (@Tropic.Lin.radd q5 q12 q11 _
                                                       (Tropic.spot_intro q5 q12 10 q11 21 rfl rfl) q3 _ (@Tropic.spot_intro q5 q12 7 q3 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) (@Tropic.Op.subRow q5 q8 q3)))
                                                     have q28 := Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q5 q12 9 q10 21 rfl rfl) rfl
                                                     have q29 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q28
                                                     let q32 := Tropic.Step.two q5
                                                     have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 6 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q12 7 q3 21 rfl rfl)
                                                       (Tropic.Op.subRow q5 q3 q2)
                                                     have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 8 _ 21 rfl rfl) q10 _
                                                       (Tropic.spot_intro q5 q12 9 q10 21 rfl rfl) q3 _ (Tropic.spot_intro q5 q12 7 q3 21 rfl rfl) (@Tropic.Op.subRow q5 q3 q10)))
                                                     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ q20) _ q34
                                                     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rzNeg q5 q12 _ q15) _ q18) _ q35
                                                     have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                                                     have q38 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q12 9 q10 21 rfl rfl) q37
                                                     have q39 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q36) (Tropic.Pack.spot (Nat.pow 21 9)) q38
                                                     have q43 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q12 8 _ 21 rfl rfl) (Tropic.Op.maxY q5 q2 q10)
                                                     have q61 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q5 q12 6 q9 21 rfl rfl) (Tropic.Op.maxX q5 q2 q10)
                                                     have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ q20) _ (@Tropic.Lin.rzPlus q5 q12 _ q33 _ (@Tropic.Lin.radd q5 q12 q11 _ (Tropic.spot_intro q5 q12 10 q11 21 rfl rfl) q3 _
                                                       (Tropic.spot_intro q5 q12 7 q3 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) (@Tropic.Op.subRow q5 q8 q3)))
                                                     have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rzNeg q5 q12 _ q15) _ q18) _ q63
                                                     have q87 := fun (q1 : ¬max (f qi1 qi2) (g qi1 qi2) - g qi1 qi2 = q3) => have q56 := (fun (q54 : Tropic.Good q5 false false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q5 q8 q3) q54) :);
                                                       have q58 := (fun (q26 : ¬Tropic.Good q5 false false q7) => have q30 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) (Tropic.Op.maxComp q5
                                                       (f qi1 qi2) (g qi1 qi2) q26) :); have q40 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q5 (f qi1 qi2) (g qi1 qi2) q26) :); have q41 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                                       (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) q40 :); have q48 := (fun (q46 : Tropic.Good q5 true true q7) => have q47 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q5 (f qi1 qi2)
                                                       (g qi1 qi2)) q46 :); (q26 q47 :) :); have q50 := (fun (q31 : ¬Tropic.Cmp q5 q32 q7 q9) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q5 q12 6 q9 21 rfl rfl) q31 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q42 (Tropic.Pack.spot
                                                       (Nat.pow 21 8)) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q41 _ q44 :); (Tropic.Lin.finish q5 q12 true q7 true (Tropic.Pack.spot
                                                       (Nat.pow 21 0)) (Tropic.spot_intro q5 q12 0 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))))) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.spot (Nat.pow 21 8)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q39 _ q45) 0 (@Tropic.checked q5 q12 _ 21 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q26 :);
                                                       have q52 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (@Tropic.spot_intro q5 q12 8 _ 21 rfl rfl) (Tropic.Op.maxComp q5 q2 q10 q51) :); have q53 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.spot (Nat.pow 21 3)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q52 :); (Tropic.Lin.finish q5 q12 false q11 false (Tropic.Pack.spot (Nat.pow 21 10))
                                                       (Tropic.spot_intro q5 q12 10 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                                       (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot
                                                       (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q53) 0 (@Tropic.checked q5 q12 _ 21 rfl rfl) q56 :) :); have q59 := (Tropic.Step.of_zero _ _ true
                                                       (byContradiction q58) :); have q60 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q12 0 q7 21 rfl rfl) q59 :); have q67 := (fun (q65 : Tropic.Cmp q5 q32 q11 q7) =>
                                                       Tropic.Step.cmp_link _ _ _ _ q65 q56 (byContradiction q58) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 0 q7 21 rfl rfl) q67 :); have q73 := (fun
                                                       (q62 : ¬Tropic.Cmp q5 q32 q11 q9) => have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q12 6 q9 21 rfl rfl) q62 :); have q70 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.spot (Nat.pow 21 0)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ false q11 _ q64) _ q70 :); (Tropic.Lin.finish q5 q12 false q11 false (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q5 q12 10 q11 21 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 21 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) q71 0
                                                       (@Tropic.checked q5 q12 _ 21 rfl rfl) q56 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q73) q56 :); have q75 := (Tropic.Step.of_zero _
                                                       (Tropic.Op.sub q5 q3 q10) true (Tropic.Op.maxComp q5 q2 q10 q74) :); have q76 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q5 q12 8 _ 21 rfl rfl) q75 :);
                                                       have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q60 _ q77 :); have q82 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (@Tropic.spot_intro q5 q12 8 _ 21 rfl rfl)
                                                       (Tropic.Op.maxComp q5 q2 q10 q74) :); have q85 := (fun (q79 : Tropic.Good q5 true true q8) => have q80 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 (f qi1 qi2) (g qi1 qi2)) q79 :);
                                                       have q81 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q5 q12 3 q8 21 rfl rfl) q80 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q81
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q82 :); (Tropic.Lin.finish q5 q12 false q11 false (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q5 q12 10 q11 21 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 21 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q29 _ q83) 0 (@Tropic.checked q5 q12 _ 21 rfl rfl) q56 :) :);
                                                       (Tropic.Lin.finish q5 q12 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q78) 0 (@Tropic.checked q5 q12 _ 21 rfl rfl) q85 :)
                                                     exact byContradiction q87))

theorem Eval.d₁ (h : s.Eval A f) (k : s.Eval B g) :
    s.Val (A.d₁ B) (fun x y => |f x y - g x y|) := by
  unfold Flag.d₁
  exact ((h.over k).add (k.over h)).congr _ (by intros; (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2
                                                         let q2 := f qi1 qi2 - g qi1 qi2
                                                         let q3 := max q2 0
                                                         let q4 := g qi1 qi2 - f qi1 qi2
                                                         let q5 := max q4 0
                                                         let q6 := q3 + q5
                                                         let q7 := |q2|
                                                         have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                         let q10 := Tropic.Op.sub q9 q3 q2
                                                         let q11 := Tropic.Step.zero q9
                                                         let q12 := Tropic.Op.sub q9 q3 q11
                                                         let q13 := Tropic.Op.sub q9 q5 q4
                                                         let q14 := Tropic.Op.sub q9 q5 q11
                                                         let q15 := Tropic.Op.neg q9 q2
                                                         let q16 := Tropic.Op.sub q9 q7 q2
                                                         let q17 := Tropic.Op.sub q9 q6 q7
                                                         let q18 : (Tropic.Basis q9) := { base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q2) fun h => g qi1 qi2) (Tropic.fork q9 2
                                                                                            (fun h => f qi1 qi2) fun h => q10)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q3) fun h => q12) (Tropic.fork q9 6 (fun h => q11) fun h => q4)))
                                                                                            (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q13) fun h => q5) (Tropic.fork q9 10 (fun h => q14) fun h => q15))
                                                           (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q16) fun h => q7) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 q7 q15) (Tropic.fork q9 15 (fun h => q6) fun h => q17)))) }
                                                         have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl)
                                                           (Tropic.Op.subRow q9 q3 q2)
                                                         have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl)
                                                           (Tropic.Op.subRow q9 q3 q11)
                                                         have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                                         have q22 := Tropic.spot_intro q9 q18 1 (g qi1 qi2) 29 rfl rfl
                                                         have q23 := Tropic.spot_intro q9 q18 2 (f qi1 qi2) 29 rfl rfl
                                                         have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ q22 _ _ q23 (Tropic.Op.subRow q9 (f qi1 qi2) (g qi1 qi2))
                                                         have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) _ _ q23 _ _ q22 (Tropic.Op.subRow q9 (g qi1 qi2) (f qi1 qi2))
                                                         have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl)
                                                           (Tropic.Op.subRow q9 q5 q11)
                                                         have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (@Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _
                                                           (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (@Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) (@Tropic.Op.subRow q9 q5 q4))) _ q26
                                                         have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
                                                         have q29 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                         have q30 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q29
                                                         have q31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q30 2
                                                         have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q28) _ q31
                                                         have q33 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Op.maxX q9 q2 q11)
                                                         have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q16 _ (@Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q2 _
                                                           (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q2))) _ (@Tropic.Lin.radd q9 q18 _ _
                                                           (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15))
                                                         have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q2 _
                                                           (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) (@Tropic.Op.negRow q9 q2))) _ q35
                                                         have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzTimes q9 q18 _ q19 2) _ (@Tropic.Lin.rzTimes q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q20) 2)) _ q36
                                                         have q38 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                         have q39 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q38
                                                         have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q37) (Tropic.Pack.spot (Nat.pow 29 6)) q39
                                                         have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q24) _ q20) _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q25) _
                                                           (@Tropic.Lin.radd q9 q18 q13 _ (@Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl)
                                                           (@Tropic.Op.subRow q9 q5 q4)))
                                                         have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _
                                                           (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15))) _ (@Tropic.Lin.rzNeg q9 q18 _
                                                           (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) q6 _ (@Tropic.spot_intro q9 q18 15 q6 29 rfl rfl)
                                                           (@Tropic.Op.subRow q9 q6 q7)))
                                                         have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q3 _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) q5 _
                                                           (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) q6 _ (@Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q18 q15 _ (@Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q2 _
                                                           (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) (@Tropic.Op.negRow q9 q2))) _ q43
                                                         have q45 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44)
                                                         let q50 := Tropic.Step.two q9
                                                         have q53 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) (Tropic.Op.maxX q9 q4 q11)
                                                         have q57 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q29
                                                         have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q57 2
                                                         have q59 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q10 _ q28) _ q58
                                                         have q69 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl)
                                                           (Tropic.Op.negRow q9 q2)
                                                         have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl)
                                                           (Tropic.Op.subRow q9 q7 q2)
                                                         have q71 := Tropic.Lin.rzPlus _ _ _ q70 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q15 _
                                                           (Tropic.spot_intro q9 q18 11 q15 29 rfl rfl) q7 _ (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) (@Tropic.Op.subRow q9 q7 q15)))
                                                         have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzTimes q9 q18 _ (Tropic.Lin.rzNeg _ _ _ q19) 2) _ (@Tropic.Lin.rzTimes q9 q18 _ q20 2)) _
                                                           (Tropic.Lin.rzPlus _ _ _ q69 _ q71)
                                                         have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q57
                                                         have q76 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxY q9 q2 q15)
                                                         have q92 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) (Tropic.Op.maxX q9 q2 q15)
                                                         have q94 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 4 q3 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) _ _ (Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) rfl
                                                         have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ q70) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) q7 _
                                                           (Tropic.spot_intro q9 q18 13 q7 29 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 15 q6 29 rfl rfl) (@Tropic.Op.subRow q9 q6 q7)))
                                                         have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ q19 _ q26) _ (Tropic.Lin.rzPlus _ _ _ q94 _ q95)
                                                         have q97 := Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) rfl
                                                         have q98 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q17 _ q96) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q97
                                                         have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ q25) _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q13 _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q4 _
                                                           (Tropic.spot_intro q9 q18 7 q4 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 9 q5 29 rfl rfl) (@Tropic.Op.subRow q9 q5 q4)) _ (@Tropic.Lin.rzNeg q9 q18 _ q26))
                                                         have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q24) _ (@Tropic.Lin.rzPlus q9 q18 _ q19 _ (@Tropic.Lin.rzNeg q9 q18 _ q20))) _ q105
                                                         have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q39 2
                                                         have q108 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q106) _ q107
                                                         have q110 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) (Tropic.Op.maxY q9 q4 q11)
                                                         have q138 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Op.maxY q9 q2 q11)
                                                         have q145 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 6 q11 29 rfl rfl) q38
                                                         have q146 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q145 2
                                                         have q147 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q14 _ q106) _ q146
                                                         have q178 := fun (q1 : ¬q6 = q7) => have q86 := (fun (q84 : Tropic.Good q9 false false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q6 q7) q84) :); have q88 := (fun
                                                           (q41 : ¬Tropic.Good q9 false false q10) => have q46 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q11 q41) :);
                                                           have q47 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q46 :); have q51 := (Tropic.Step.of_zero _ q12 true
                                                           (Tropic.Op.maxComp q9 q2 q11 q41) :); have q52 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) q51 :); have q62 := (fun
                                                           (q60 : Tropic.Good q9 true true q10) => have q61 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q9 q2 q11) q60 :); (q41 q61 :) :); have q64 := (fun
                                                           (q49 : ¬Tropic.Cmp q9 q50 q10 q14) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q49 :); have q55 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.spot (Nat.pow 29 8)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 5))) q52 _ q55 :); (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q56) 0
                                                           (@Tropic.checked q9 q18 _ 29 rfl rfl) q62 :) :); have q66 := (fun (q48 : ¬Tropic.Good q9 false false q13) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q64) q41
                                                           (Tropic.Op.maxComp q9 q4 q11 q48) :); have q67 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) (byContradiction q66) :);
                                                           have q74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q52 2 :); have q80 := (fun (q68 : ¬Tropic.Cmp q9 q50 q10 q16) =>
                                                           have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q68 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 12))) q75 (Tropic.Pack.spot (Nat.pow 29 14)) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q73 _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q77) :);
                                                           (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 4))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 4)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 5))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 14))))) q78 1
                                                           (@Tropic.checked q9 q18 _ 29 rfl rfl) q62 :) :); have q81 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q80) q41 :); have q82 := (Tropic.Lin.ofGood _ _ false q17 false _ _
                                                           (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q15 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q67
                                                           (Tropic.Pack.spot (Nat.pow 29 14)) q82 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot
                                                           (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot
                                                           (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot
                                                           (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot
                                                           (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot
                                                           (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q83) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q86 :) :);
                                                           have q89 := (Tropic.Step.of_zero _ _ true (byContradiction q88) :); have q90 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q89 :);
                                                           have q91 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q90 2 :); have q101 := (fun (q99 : Tropic.Cmp q9 q50 q17 q10) =>
                                                           Tropic.Step.cmp_link _ _ _ _ q99 q86 (byContradiction q88) :); have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q101 :);
                                                           have q133 := (fun (q34 : ¬Tropic.Good q9 false false q12) => have q115 := (fun (q113 : Tropic.Good q9 true true q12) => have q114 := (Tropic.Step.sign_zero _ q12
                                                           (Tropic.Op.maxY q9 q2 q11) q113 :); (q34 q114 :) :); have q117 := (fun (q104 : ¬Tropic.Cmp q9 q50 q12 q13) => have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q104 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q109 (Tropic.Pack.spot
                                                           (Nat.pow 29 10)) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q90 _ q111 :); (Tropic.Lin.finish q9 q18 true q12 true
                                                           (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))))
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q112) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q115 :) :);
                                                           have q118 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q117) q34 :); have q120 := (fun (q103 : Tropic.Cmp q9 q50 q17 q14) => Tropic.Step.cmp_link _ _ _ _ q103 q86
                                                           (Tropic.Op.maxComp q9 q4 q11 q118) :); have q121 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q120 :); have q126 := (fun
                                                           (q93 : ¬Tropic.Cmp q9 q50 q17 q16) => have q122 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q93 :);
                                                           have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q121 (Tropic.Pack.spot (Nat.pow 29 12)) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q102 _ q123 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16))
                                                           (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10))
                                                           (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                           (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 12)))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q98 _ q124) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q86 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q126) q86 :);
                                                           have q128 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q7 q15) true (Tropic.Op.maxComp q9 q2 q15 q127) :); have q129 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                           (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 12)) q92 (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 14))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ q40 _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q130) :); (Tropic.Lin.finish q9 q18 true q12 true (Tropic.Pack.spot
                                                           (Nat.pow 29 5)) (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) 2)) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 13))))))) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) 2) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))) q131 1 (@Tropic.checked q9 q18 _ 29 rfl rfl) q115 :) :);
                                                           have q134 := (Tropic.Step.of_zero _ _ true (byContradiction q133) :); have q135 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) q134 :);
                                                           have q137 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 3 q10 29 rfl rfl) q89 :); have q152 := (fun (q136 : ¬Tropic.Good q9 false false q14) => have q140 := (fun
                                                           (q139 : ¬Tropic.Good q9 false false q13) => q136 (Tropic.Op.maxComp q9 q4 q11 q139) :); have q141 := (Tropic.Step.of_zero _ _ true (byContradiction q140) :);
                                                           have q142 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q138
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q137 _ q143 :);
                                                           have q150 := (fun (q148 : Tropic.Good q9 true true q14) => have q149 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q9 q4 q11) q148 :); (q136 q149 :) :);
                                                           (Tropic.Lin.finish q9 q18 true q14 true (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 29 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 9)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Lin.plus _ _ _ _ _ q147 _ q144) 0
                                                           (@Tropic.checked q9 q18 _ 29 rfl rfl) q150 :) :); have q153 := (Tropic.Step.of_zero _ _ true (byContradiction q152) :); have q154 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                                                           (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q153 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q135 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 10))) q154 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 3)) q33 _ q155 :); have q163 := (fun
                                                           (q161 : Tropic.Cmp q9 q50 q17 q14) => Tropic.Step.cmp_link _ _ _ _ q161 q86 (byContradiction q152) :); have q164 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                           (Tropic.spot_intro q9 q18 10 q14 29 rfl rfl) q163 :); have q169 := (fun (q160 : ¬Tropic.Cmp q9 q50 q17 q16) => have q165 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                           (Tropic.spot_intro q9 q18 12 q16 29 rfl rfl) q160 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q164 (Tropic.Pack.spot
                                                           (Nat.pow 29 12)) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q102 _ q166 :); (Tropic.Lin.finish q9 q18 false q17 true
                                                           (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))
                                                           (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q167) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q86 :) :); have q170 := (Tropic.Step.cmp_link _ _ _ _
                                                           (byContradiction q169) q86 :); have q171 := (Tropic.Lin.ofGood _ _ false q17 false _ _ (@Tropic.spot_intro q9 q18 14 _ 29 rfl rfl) (Tropic.Op.maxComp q9 q2 q15 q170) :);
                                                           have q173 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 5 q12 29 rfl rfl) (byContradiction q133) :); have q174 := (Tropic.Lin.plus _ _ _ _ _ q45
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q173 :); have q176 := (fun (q157 : Tropic.Good q9 true true q13) => have q158 := (Tropic.Step.sign_zero _ q13
                                                           (Tropic.Op.maxX q9 q4 q11) q157 :); have q159 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q9 q18 8 q13 29 rfl rfl) q158 :); have q172 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q159 (Tropic.Pack.spot (Nat.pow 29 14)) q171 :); (Tropic.Lin.finish q9 q18 false q17 true (Tropic.Pack.spot (Nat.pow 29 16))
                                                           (Tropic.spot_intro q9 q18 16 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 14))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q174 _ q172) 0 (@Tropic.checked q9 q18 _ 29 rfl rfl) q86 :) :);
                                                           (Tropic.Lin.finish q9 q18 true q13 true (Tropic.Pack.spot (Nat.pow 29 8)) (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 29 9))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q156) 0
                                                              (@Tropic.checked q9 q18 _ 29 rfl rfl) q176 :)
                                                         exact byContradiction q178))

theorem Eval.owe (h : s.Eval A f) (k : s.Eval B g) {a t} (m : Scalar a t) :
    s.Val (A.owe B a) (fun x y => max (f x y + t - g x y) 0) := by
  rw [m.2,Flag.owe_eq _ _ m.1]
  exact (h.shift ..).over k

theorem Eval.d (h : s.Eval A f) (k : s.Eval B g) :
    s.Val (A.d B ^ 2) (fun x y => (f x y - g x y)^2) := by
  rw [Flag.d_sq_pair]
  exact (((h.pair h).add (k.pair k)).sub ((h.pair k).mul_l (scalar_default _))).congr _
    (by intros; simp; ring)

theorem Eval.norm (h : s.Eval A f) :
    s.Val (A.norm ^ 2) (fun x y => (f x y)^2) := by
  rw [← Flag.d_zero]
  exact (h.d (.zero _)).congr _ (by simp)

theorem Eval.tail (h : s.Eval A f) (k : s.Eval B g) {a t} (m : Scalar a t) :
    s.Val (A.tail B a ^ 2) (fun x y => max (f x y + t - g x y) 0 ^ 2) := by
  have e : A.tail B a = (A.shift t m.1 ⊔ B).d B := by
    rw [Flag.d, Flag.finePt_sup, Flag.finePt_shift,m.2]; rfl
  rw [e]
  apply (((h.shift ..).sup k).d k).congr
  intro x y
  congr 1; (set_option backward.isDefEq.respectTransparency false in
            let q2 := max (f x y + t) (g x y)
            let q3 := f x y + t - g x y
            let q4 := max q3 0
            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
            let q7 := Tropic.Op.sub q6 q2 (f x y + t)
            let q8 := Tropic.Op.sub q6 q2 (g x y)
            let q9 := Tropic.Op.sub q6 q4 q3
            let q10 := Tropic.Step.zero q6
            let q11 := Tropic.Op.sub q6 q8 q4
            let q12 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => f x y + t) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h => q8) fun h => g x y)))
                                               (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q3) (Tropic.fork q6 6 (fun h => q9) fun h => q4)) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q4 q10) (Tropic.fork q6 9 (fun h => q10) fun h =>
              q11))) }
            have q13 := Tropic.spot_intro q6 q12 1 (f x y + t) 21 rfl rfl
            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 21 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q6 q12 2 q2 21 rfl rfl) (Tropic.Op.subRow q6 q2 (f x y + t))
            have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 (g x y) 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q2 21 rfl rfl) (Tropic.Op.subRow q6 q2 (g x y))
            have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
            have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 5 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 (g x y) 21 rfl rfl) _ _ q13 (Tropic.Op.subRow q6 (f x y + t) (g x y))
            have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q9 _ (@Tropic.spot_intro q6 q12 6 q9 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q12 5 q3 21 rfl rfl) q4 _
              (@Tropic.spot_intro q6 q12 7 q4 21 rfl rfl) (@Tropic.Op.subRow q6 q4 q3))) _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 8 _ 21 rfl rfl) q10 _ (@Tropic.spot_intro q6 q12 9 q10 21 rfl rfl) q4 _
              (@Tropic.spot_intro q6 q12 7 q4 21 rfl rfl) (@Tropic.Op.subRow q6 q4 q10))
            have q19 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
            have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
            have q21 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q12 9 q10 21 rfl rfl) q20
            have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q21
            have q24 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 8 _ 21 rfl rfl) q10 _ (Tropic.spot_intro q6 q12 9 q10 21 rfl rfl) q4 _
              (@Tropic.spot_intro q6 q12 7 q4 21 rfl rfl) (@Tropic.Op.subRow q6 q4 q10)) _ (@Tropic.Lin.radd q6 q12 q11 _ (Tropic.spot_intro q6 q12 10 q11 21 rfl rfl) q4 _ (@Tropic.spot_intro q6 q12 7 q4 21 rfl rfl) q8 _
              (Tropic.spot_intro q6 q12 3 q8 21 rfl rfl) (@Tropic.Op.subRow q6 q8 q4)))
            have q25 := Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q6 q12 9 q10 21 rfl rfl) rfl
            have q26 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q25
            let q29 := Tropic.Step.two q6
            have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 6 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q12 7 q4 21 rfl rfl) (Tropic.Op.subRow q6 q4 q3)
            have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 8 _ 21 rfl rfl) q10 _ (Tropic.spot_intro q6 q12 9 q10 21 rfl rfl) q4 _
              (Tropic.spot_intro q6 q12 7 q4 21 rfl rfl) (@Tropic.Op.subRow q6 q4 q10)))
            have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ q17) _ q31
            have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.rzNeg q6 q12 _ q14) _ q15) _ q32
            have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
            have q35 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q12 9 q10 21 rfl rfl) q34
            have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q33) (Tropic.Pack.spot (Nat.pow 21 9)) q35
            have q40 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q12 8 _ 21 rfl rfl) (Tropic.Op.maxY q6 q3 q10)
            have q58 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q6 q12 6 q9 21 rfl rfl) (Tropic.Op.maxX q6 q3 q10)
            have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ q17) _ (@Tropic.Lin.rzPlus q6 q12 _ q30 _ (@Tropic.Lin.radd q6 q12 q11 _ (Tropic.spot_intro q6 q12 10 q11 21 rfl rfl) q4 _
              (Tropic.spot_intro q6 q12 7 q4 21 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 3 q8 21 rfl rfl) (@Tropic.Op.subRow q6 q8 q4)))
            have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.rzNeg q6 q12 _ q14) _ q15) _ q60
            have q84 := fun (q1 : ¬q2 - g x y = q4) => have q53 := (fun (q51 : Tropic.Good q6 false false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q8 q4) q51) :); have q55 := (fun (q23 : ¬Tropic.Good q6 false false q7) =>
              have q27 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q6 q12 3 q8 21 rfl rfl) (Tropic.Op.maxComp q6 (f x y + t) (g x y) q23) :); have q37 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q6 (f x y + t)
              (g x y) q23) :); have q38 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q12 3 q8 21 rfl rfl) q37 :); have q45 := (fun (q43 : Tropic.Good q6 true true q7) => have q44 := (Tropic.Step.sign_zero _ _
              (Tropic.Op.maxX q6 (f x y + t) (g x y)) q43 :); (q23 q44 :) :); have q47 := (fun (q28 : ¬Tropic.Cmp q6 q29 q7 q9) => have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 6 q9 21 rfl rfl) q28 :);
              have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q39 (Tropic.Pack.spot (Nat.pow 21 8)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 21 3))) q38 _ q41 :); (Tropic.Lin.finish q6 q12 true q7 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q6 q12 0 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
              (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 21 7)))))))) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))
              (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q42) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q45 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q47) q23 :);
              have q49 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (@Tropic.spot_intro q6 q12 8 _ 21 rfl rfl) (Tropic.Op.maxComp q6 q3 q10 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q27
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q49 :); (Tropic.Lin.finish q6 q12 false q11 false (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q6 q12 10 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q50) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q53 :) :); have q56 := (Tropic.Step.of_zero _ _ true
              (byContradiction q55) :); have q57 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q12 0 q7 21 rfl rfl) q56 :); have q64 := (fun (q62 : Tropic.Cmp q6 q29 q11 q7) => Tropic.Step.cmp_link _ _ _ _ q62 q53
              (byContradiction q55) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q12 0 q7 21 rfl rfl) q64 :); have q70 := (fun (q59 : ¬Tropic.Cmp q6 q29 q11 q9) =>
              have q66 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 6 q9 21 rfl rfl) q59 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 0)) q65 (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 21 6))) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q61) _ q67 :); (Tropic.Lin.finish q6 q12 false q11 false (Tropic.Pack.spot (Nat.pow 21 10))
              (Tropic.spot_intro q6 q12 10 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) q68 0
              (@Tropic.checked q6 q12 _ 21 rfl rfl) q53 :) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q70) q53 :); have q72 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q4 q10) true (Tropic.Op.maxComp q6 q3 q10 q71) :);
              have q73 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q12 8 _ 21 rfl rfl) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q58 (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 21 8))) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q57 _ q74 :); have q79 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (@Tropic.spot_intro q6 q12 8 _ 21 rfl rfl)
              (Tropic.Op.maxComp q6 q3 q10 q71) :); have q82 := (fun (q76 : Tropic.Good q6 true true q8) => have q77 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q6 (f x y + t) (g x y)) q76 :);
              have q78 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q6 q12 3 q8 21 rfl rfl) q77 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q78 (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 21 8))) q79 :); (Tropic.Lin.finish q6 q12 false q11 false (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q6 q12 10 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
              (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q80) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q53 :) :);
              (Tropic.Lin.finish q6 q12 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                 (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))
                 (Tropic.Lin.plus _ _ _ _ _ q22 _ q75) 0 (@Tropic.checked q6 q12 _ 21 rfl rfl) q82 :)
            exact byContradiction q84)

example : X.d Y ^ 2 = X.pair X + Y.pair Y - 2 * X.pair Y := by
  (suffices qqq0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (x - y) ^ 2 = x * x + y * y - 2 * (x * y) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := Eval.d (@Eval.x G κ C V X Y (stageOf X Y)) (@Eval.y G κ C V X Y (stageOf X Y))
      have qq2 := Eval.pair (@Eval.x G κ C V X Y (stageOf X Y)) (@Eval.x G κ C V X Y (stageOf X Y))
      have qq3 := Eval.pair (@Eval.y G κ C V X Y (stageOf X Y)) (@Eval.y G κ C V X Y (stageOf X Y))
      have qq4 := Eval.pair (@Eval.x G κ C V X Y (stageOf X Y)) (@Eval.y G κ C V X Y (stageOf X Y))
      have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have qq6 := Val.sub (Val.add qq2 qq3) (Val.mul_l qq4 (@scalar_default G 2))
      have qq7 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) ((x - y) ^ 2) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
        (fixed ℝ)) _ (x * x + y * y) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (x * y))) :) qqq0
      exact finish _ (eq qq1 qq6) qq7))
  intro x y mx my
  ring

example (t) (m : G.Mod t) (hx : X.box t) (hy : Y.box t) :
    |(X + Y).tr| ≤ 2 * (G.res' t m * V.dim) := by
  (suffices qqq0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → |x| ≤ t → |y| ≤ t → |x + y| ≤ 2 * (t * 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := Eval.add (@Eval.x G κ C V X Y (stageOf X Y)) (@Eval.y G κ C V X Y (stageOf X Y))
      have qq2 := Val.mul_l (@dim G κ C V X Y (stageOf X Y)) (scalar_rep _ m)
      have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have qq4 := goal_abs (Eval.tr qq1) (Val.mul_l qq2 (@scalar_default G 2))
      have qq5 := Eval.box_iff (@Eval.y G κ C V X Y (stageOf X Y)) t
      have qq6 := Eval.box_iff (@Eval.x G κ C V X Y (stageOf X Y)) t
      have qq7 := usingHyp _ (usingHyp _ qq4 (Two.hyp qq5) hy) (Two.hyp qq6) hx
      have qq8 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (|x| ≤ t) → (|y| ≤ t) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (|x + y|) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
        (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (t * 1))) qqq0
      exact finish _ qq7 qq8))
  intros
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 _ _ qqi3 qqi4
   let qq2 := qqi1 + qqi2
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
   let qq6 := Tropic.Op.neg qq5 qq2
   let qq7 := Tropic.Op.sub qq5 |qq2| (2 * (t * 1))
   let qq8 : (Tropic.Basis qq5) := { base := 45, env := Tropic.fork qq5 10 (Tropic.fork qq5 4 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qqi1) fun h => qqi2) (Tropic.fork qq5 2 (fun h => qq2) (Tropic.fork qq5 3 (fun h => qq6) fun h =>
                                       Tropic.Step.zero qq5))) (Tropic.fork qq5 7 (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 |qq2| qq6) (Tropic.fork qq5 6 (fun h => |qq2|) fun h => t * 1)) (Tropic.fork qq5 8 (fun h => t)
                                       (Tropic.fork qq5 9 (fun h => 2 * (t * 1)) fun h => qq7)))) (Tropic.fork qq5 15 (Tropic.fork qq5 12 (Tropic.fork qq5 11 (fun h => Tropic.Op.neg qq5 qqi1) fun h =>
     Tropic.Op.sub qq5 |qqi1| (Tropic.Op.neg qq5 qqi1)) (Tropic.fork qq5 13 (fun h => |qqi1|) (Tropic.fork qq5 14 (fun h => Tropic.Op.sub qq5 |qqi1| t) fun h => Tropic.Op.neg qq5 qqi2))) (Tropic.fork qq5 18 (Tropic.fork qq5 16 (fun h =>
     Tropic.Op.sub qq5 |qqi2| (Tropic.Op.neg qq5 qqi2)) (Tropic.fork qq5 17 (fun h => |qqi2|) fun h => Tropic.Op.sub qq5 |qqi2| t)) (Tropic.fork qq5 19 (fun h => Tropic.Op.sub qq5 |qq2| qq2) (Tropic.fork qq5 20 (fun h =>
     Tropic.Op.sub qq5 |qqi1| qqi1) fun h => Tropic.Op.sub qq5 |qqi2| qqi2)))) }
   have qq9 := Tropic.spot_intro qq5 qq8 4 (Tropic.Step.zero qq5) 45 rfl rfl
   have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq8 3 qq6 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 2 qq2 45 rfl rfl) _ _ qq9 (Tropic.Op.negRow qq5 qq2)
   have qq11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq5 qq8 5 _ 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 3 qq6 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 6 (|qq2|) 45 rfl rfl) (Tropic.Op.subRow qq5 (|qq2|) qq6)
   have qq12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq10) _ qq11
   have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq8 0 qqi1 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 1 qqi2 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 2 qq2 45 rfl rfl) rfl
   have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq13) _ qq12
   have qq15 := Tropic.Op.flipMul qq5 t (Tropic.Step.one qq5) (t * 1) rfl
   have qq16 := Tropic.Op.scaleMul _ _ _ _ _ _ qq15 (Tropic.Op.oneRow qq5)
   have qq17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq5 qq8 7 (t * 1) 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 8 t 45 rfl rfl) _ _ qq16
   have qq18 := Tropic.spot_intro qq5 qq8 9 (2 * (t * 1)) 45 rfl rfl
   have qq19 := Tropic.Op.scaleMul qq5 2 (t * 1) (2 * (t * 1)) 1 2 rfl (Tropic.Op.castRow qq5 2)
   have qq20 := Tropic.Lin.rscale _ _ _ _ qq18 _ _ (Tropic.spot_intro qq5 qq8 7 (t * 1) 45 rfl rfl) _ _ qq19
   have qq21 := Tropic.Lin.rzPlus _ _ _ qq20 _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 qq7 _ (@Tropic.spot_intro qq5 qq8 10 qq7 45 rfl rfl) _ _ qq18 _ _ (Tropic.spot_intro qq5 qq8 6 (|qq2|) 45 rfl rfl)
     (@Tropic.Op.subRow qq5 _ _)))
   have qq22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ qq17 2) _ qq21
   have qq23 := Tropic.spot_intro qq5 qq8 11 (Tropic.Op.neg qq5 qqi1) 45 rfl rfl
   have qq24 := Tropic.Lin.radd _ _ _ _ qq23 _ _ (Tropic.spot_intro qq5 qq8 0 qqi1 45 rfl rfl) _ _ qq9 (Tropic.Op.negRow qq5 qqi1)
   have qq25 := Tropic.spot_intro qq5 qq8 14 (Tropic.Op.sub qq5 |qqi1| t) 45 rfl rfl
   have qq26 := Tropic.Lin.radd _ _ _ _ qq25 _ _ (Tropic.spot_intro qq5 qq8 8 t 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 13 (|qqi1|) 45 rfl rfl) (Tropic.Op.subRow qq5 (|qqi1|) t)
   have qq27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 _ _ (@Tropic.spot_intro qq5 qq8 12 _ 45 rfl rfl) _ _ qq23 _ _ (@Tropic.spot_intro qq5 qq8 13 _ 45 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ qq26
   have qq28 := Tropic.spot_intro qq5 qq8 15 (Tropic.Op.neg qq5 qqi2) 45 rfl rfl
   have qq29 := Tropic.Lin.radd _ _ _ _ qq28 _ _ (Tropic.spot_intro qq5 qq8 1 qqi2 45 rfl rfl) _ _ qq9 (Tropic.Op.negRow qq5 qqi2)
   have qq30 := Tropic.spot_intro qq5 qq8 18 (Tropic.Op.sub qq5 |qqi2| t) 45 rfl rfl
   have qq31 := Tropic.Lin.radd _ _ _ _ qq30 _ _ (Tropic.spot_intro qq5 qq8 8 t 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 17 (|qqi2|) 45 rfl rfl) (Tropic.Op.subRow qq5 (|qqi2|) t)
   have qq32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 _ _ (@Tropic.spot_intro qq5 qq8 16 _ 45 rfl rfl) _ _ qq28 _ _ (@Tropic.spot_intro qq5 qq8 17 _ 45 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ qq31
   have qq33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq24 _ qq27) _ (Tropic.Lin.rzPlus _ _ _ qq29 _ qq32)
   have qq34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq14 _ qq22) _ qq33
   have qq35 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq5)
   have qq36 := Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq9 (Tropic.Step.of_zero _ _ false qq35)
   have qq38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq5 qq8 _ qq13 _ (@Tropic.Lin.radd qq5 qq8 _ _ (@Tropic.spot_intro qq5 qq8 19 _ 45 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq8 2 qq2 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 6
     (|qq2|) 45 rfl rfl) (@Tropic.Op.subRow qq5 _ qq2))) _ (@Tropic.Lin.rzPlus qq5 qq8 _ (Tropic.Lin.rzTimes _ _ _ qq17 2) _ qq20)
   have qq39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 qq7 _ (Tropic.spot_intro qq5 qq8 10 qq7 45 rfl rfl) _ _ qq18 _ _ (Tropic.spot_intro qq5 qq8 6 (|qq2|) 45 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _
     (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 _ _ (@Tropic.spot_intro qq5 qq8 20 _ 45 rfl rfl) qqi1 _ (Tropic.spot_intro qq5 qq8 0 qqi1 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 13 (|qqi1|) 45 rfl rfl)
     (@Tropic.Op.subRow qq5 _ qqi1)))
   have qq40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq8 _ (@Tropic.Lin.radd qq5 qq8 _ _ (@Tropic.spot_intro qq5 qq8 21 _ 45 rfl rfl) qqi2 _ (Tropic.spot_intro qq5 qq8 1 qqi2 45 rfl rfl) _ _ (Tropic.spot_intro qq5 qq8 17
     (|qqi2|) 45 rfl rfl) (@Tropic.Op.subRow qq5 _ qqi2))) _ qq31
   have qq41 := Tropic.Lin.rzPlus _ _ _ qq39 _ (Tropic.Lin.rzPlus _ _ _ qq26 _ qq40)
   have qq42 := Tropic.Lin.ofZero _ _ true qq7 _ (Tropic.Lin.rzPlus _ _ _ qq38 _ qq41)
   have qq43 := Tropic.spot_intro qq5 qq8 20 (Tropic.Op.sub qq5 |qqi1| qqi1) 45 rfl rfl
   have qq44 := Tropic.Lin.ofGood _ _ true qq7 false _ _ qq43 (Tropic.Op.maxX qq5 qqi1 (Tropic.Op.neg qq5 qqi1))
   have qq45 := Tropic.spot_intro qq5 qq8 19 (Tropic.Op.sub qq5 |qq2| qq2) 45 rfl rfl
   have qq48 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 |qqi1| t)) (Tropic.Op.leSub qq5 (|qqi1|) t) qqi3
   have qq49 := Tropic.spot_intro qq5 qq8 21 (Tropic.Op.sub qq5 |qqi2| qqi2) 45 rfl rfl
   have qq50 := Tropic.Lin.ofGood _ _ true qq7 false _ _ qq49 (Tropic.Op.maxX qq5 qqi2 (Tropic.Op.neg qq5 qqi2))
   have qq51 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 |qqi2| t)) (Tropic.Op.leSub qq5 (|qqi2|) t) qqi4
   have qq52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 21)) qq50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq30 qq51)
   have qq53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq25 qq48) _ qq52
   have qq64 := Tropic.Lin.ofGood _ _ true qq7 false _ _ (@Tropic.spot_intro qq5 qq8 12 _ 45 rfl rfl) (Tropic.Op.maxY qq5 qqi1 (Tropic.Op.neg qq5 qqi1))
   have qq65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 12)) qq64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq25 qq48)
   have qq66 := Tropic.Lin.ofGood _ _ true qq7 false _ _ (@Tropic.spot_intro qq5 qq8 16 _ 45 rfl rfl) (Tropic.Op.maxY qq5 qqi2 (Tropic.Op.neg qq5 qqi2))
   have qq67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 16)) qq66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq30 qq51)
   have qq70 := fun (qq1 : ¬|qq2| ≤ 2 * (t * 1)) => have qq57 := (fun (qq55 : Tropic.Good qq5 true true qq7) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq5 _ _) qq55) :); have qq59 := (fun (qq37 : Tropic.Good qq5 false false
     (Tropic.Op.sub qq5 |qq2| qq2)) => have qq46 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq45 (Tropic.Step.of_zero _ _ true qq37) :); have qq47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))) qq46
     (Tropic.Pack.spot (Nat.pow 45 20)) qq44 :); have qq54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq42 _ qq47) _ qq53 :); (Tropic.Lin.finish qq5 qq8 true qq7 true (Tropic.Pack.spot (Nat.pow 45 10))
     (Tropic.spot_intro qq5 qq8 10 qq7 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot
     (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 19)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 8)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))) (Tropic.Pack.spot
     (Nat.pow 45 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))) qq54 0
     (@Tropic.checked qq5 qq8 _ 45 rfl rfl) qq57 :) :); have qq60 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq5 |qq2| qq6) true (Tropic.Op.maxComp qq5 qq2 qq6 qq59) :); have qq61 := (Tropic.Lin.ofGood _ _ _ qq7 _ _ _
     (@Tropic.spot_intro qq5 qq8 5 _ 45 rfl rfl) qq60 :); have qq62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 4)) qq36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) qq61 :); have qq63 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq7 _ qq34) _ qq62 :); have qq68 := (Tropic.Lin.plus _ _ _ _ _ qq63 _ (Tropic.Lin.plus _ _ _ _ _ qq65 _ qq67) :);
     (Tropic.Lin.finish qq5 qq8 true qq7 true (Tropic.Pack.spot (Nat.pow 45 10)) (@Tropic.spot_intro _ _ 10 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 45 8)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12))
        (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))))) qq68 0 (@Tropic.checked qq5 qq8 _ 45 rfl rfl) qq57 :)
   exact byContradiction qq70)

example : (X.cut 1).leak (Y.cut 0) ≤ X.owe Y 0 := by
  (suffices qqq0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (1 ≤ x ∧ ¬0 ≤ y) (@instDecidableAnd (1 ≤ x) (¬0 ≤ y)
     (propDecidable (1 ≤ x)) (@instDecidableNot (0 ≤ y) (propDecidable (0 ≤ y)))) 1 0) (max (x + 0 - y) 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := Mark.leak (Eval.cut (@Eval.x G κ C V X Y (stageOf X Y)) 1) (Eval.cut (@Eval.y G κ C V X Y (stageOf X Y)) 0)
      have qq2 := Eval.owe (@Eval.x G κ C V X Y (stageOf X Y)) (@Eval.y G κ C V X Y (stageOf X Y)) (@scalar_default G 0)
      have qq3 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (if 1 ≤ x ∧ ¬0 ≤ y then 1 else 0) (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El
        (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (@Scale.R.val G 0)) y) 0)) qqq0
      exact finish _ (le qq1 qq2) qq3))
  intros
  split_ifs with h
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _
     let qq2 := qqi1 + 0
     let qq3 := qq2 - qqi2
     let qq4 := max qq3 0
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq7 := Tropic.Step.zero qq6
     let qq8 := Tropic.Step.one qq6
     let qq9 := Tropic.Op.sub qq6 qq8 qq4
     let qq10 := Tropic.Op.sub qq6 qq8 qqi1
     let qq11 : (Tropic.Basis qq6) := { base := 21, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qqi1) fun h => qq7) (Tropic.fork qq6 2 (fun h => qq2) (Tropic.fork qq6 3 (fun h => qq3) fun h => qqi2)))
                                          (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => Tropic.Op.sub qq6 qq4 qq3) fun h => qq4) (Tropic.fork qq6 7 (fun h => qq9) (Tropic.fork qq6 8 (fun h => qq8) fun h => qq10))) }
     have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq11 0 qqi1 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 1 qq7 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 2 qq2 21 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq2)
     have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq11 3 qq3 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 4 qqi2 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 2 qq2 21 rfl rfl) (Tropic.Op.subRow qq6 qq2 qqi2)
     have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq12) _ qq13
     have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq11 9 qq10 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 0 qqi1 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 8 qq8 21 rfl rfl) (Tropic.Op.subRow qq6 qq8 qqi1)
     have qq16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq11 _ (@Tropic.Lin.radd qq6 qq11 qq9 _ (@Tropic.spot_intro qq6 qq11 7 qq9 21 rfl rfl) qq4 _ (@Tropic.spot_intro qq6 qq11 6 qq4 21 rfl rfl) qq8 _
       (@Tropic.spot_intro qq6 qq11 8 qq8 21 rfl rfl) (@Tropic.Op.subRow qq6 qq8 qq4))) _ qq15
     have qq17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq11 _ (@Tropic.Lin.radd qq6 qq11 _ _ (@Tropic.spot_intro qq6 qq11 5 _ 21 rfl rfl) qq3 _ (Tropic.spot_intro qq6 qq11 3 qq3 21 rfl rfl) qq4 _
       (@Tropic.spot_intro qq6 qq11 6 qq4 21 rfl rfl) (@Tropic.Op.subRow qq6 qq4 qq3))) _ qq16
     have qq18 := Tropic.Lin.ofZero _ _ true qqi2 _ (Tropic.Lin.rzPlus _ _ _ qq14 _ qq17)
     have qq19 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq7)
     have qq20 := Tropic.Lin.ofGood _ _ _ qqi2 _ _ _ (Tropic.spot_intro qq6 qq11 1 qq7 21 rfl rfl) qq19
     have qq21 := Tropic.Lin.plus qq6 qq11 true qqi2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) qq18 (Tropic.Pack.spot (Nat.pow 21 1)) qq20
     have qq26 := @Iff.mp (1 ≤ qqi1) (Tropic.Good qq6 true true qq10) (Tropic.Op.leSub qq6 qq8 qqi1) (And.left h)
     have qq27 := Tropic.Lin.ofGood _ _ _ qqi2 _ _ _ (Tropic.spot_intro qq6 qq11 9 qq10 21 rfl rfl) qq26
     have qq29 := Tropic.spot_intro qq6 qq11 5 (Tropic.Op.sub qq6 qq4 qq3) 21 rfl rfl
     have qq30 := Tropic.Lin.ofGood _ _ true qqi2 false _ _ qq29 (Tropic.Op.maxX qq6 qq3 qq7)
     have qq32 := Tropic.checked qq6 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
       (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
       (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 1))) 21 rfl rfl
     have qq33 := @Iff.mp _ (¬Tropic.Good qq6 true false qqi2) (Iff.refl (¬0 ≤ qqi2)) (And.right h)
     have qq35 := fun (qq1 : ¬1 ≤ qq4) => have qq24 := (fun (qq22 : ¬Tropic.Good qq6 true false qq9) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 qq8 qq4) (@Tropic.Step.sign_cover qq6 qq9 qq22)) :);
       have qq25 := (Tropic.Lin.ofGood qq6 qq11 true qqi2 false qq9 (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro qq6 qq11 7 qq9 21 rfl rfl) (byContradiction qq24) :); have qq28 := (Tropic.Lin.plus qq6 qq11 true qqi2
       (Tropic.Pack.spot (Nat.pow 21 7)) qq25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) qq27 :); have qq31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) qq30 _ qq28 :);
       (Tropic.Lin.finish qq6 qq11 true qqi2 false (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro qq6 qq11 4 qqi2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
          (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 1)))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ qq21 _ qq31) 0 qq32 qq33 :)
     exact byContradiction qq35)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _
     have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     have qq3 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
       ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
            Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
            (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 1
       (fun h => Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => max (qqi1 + 0 - qqi2) 0) }) 0
       (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) 7 rfl rfl
     have qq4 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
       ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
            Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
            (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 1
       (fun h => Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => max (qqi1 + 0 - qqi2) 0) }) 1
       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) 7 rfl rfl
     have qq5 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
       ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
            Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
            (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 1
       (fun h => Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => max (qqi1 + 0 - qqi2) 0) }) 2 (max (qqi1 + 0 - qqi2) 0) 7 rfl rfl
     have qq6 := Tropic.Op.subRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (max (qqi1 + 0 - qqi2) 0)
       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
     have qq7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ qq3 _ _ qq4 _ _ qq5 qq6)
     have qq8 := Tropic.Lin.ofZero ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
       ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
            Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
            (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 1
       (fun h => Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => max (qqi1 + 0 - qqi2) 0) }) true (max (qqi1 + 0 - qqi2) 0) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) qq7
     have qq9 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
     have qq10 := Tropic.Lin.ofGood ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
       ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
            Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
            (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 1
       (fun h => Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => max (qqi1 + 0 - qqi2) 0) }) true (max (qqi1 + 0 - qqi2) 0) false
       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (Tropic.Pack.spot (Nat.pow 7 1)) qq4 (Tropic.Step.of_zero _ _ false qq9)
     have qq11 := Tropic.Op.maxY ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) (qqi1 + 0 - qqi2)
       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
     have qq12 := Tropic.Lin.ofGood ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })
       ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 0 (fun h =>
            Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
            (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } 1
       (fun h => Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }) fun h => max (qqi1 + 0 - qqi2) 0) }) true (max (qqi1 + 0 - qqi2) 0) false
       (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 } (max (qqi1 + 0 - qqi2) 0)
       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 })) (Tropic.Pack.spot (Nat.pow 7 0)) qq3 qq11
     have qq13 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) qq10 (Tropic.Pack.spot (Nat.pow 7 0)) qq12
     have qq15 := fun (qq1 : ¬0 ≤ max (qqi1 + 0 - qqi2) 0) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq8 _ qq13) 0 (@Tropic.checked _ _ _ 7 rfl rfl) qq1
     exact byContradiction qq15)

theorem Scalar.add {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (a + b) (t + u) := by
  refine ⟨m.1.add n.1,?_⟩
  rw [Scale.res_add m.1 n.1,m.2,n.2]

theorem Scalar.sub {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (a - b) (t - u) := by
  refine ⟨m.1.sub n.1,?_⟩
  rw [Scale.res_sub m.1 n.1,m.2,n.2]

theorem Scalar.mul {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (a * b) (t * u) := by
  refine ⟨m.1.mul n.1,?_⟩
  rw [Scale.res_mul m.1 n.1,m.2,n.2]

theorem Scalar.max {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (max a b) (max t u) := by
  refine ⟨m.1.max n.1,?_⟩
  rw [Scale.res_max m.1 n.1,m.2,n.2]

theorem Scalar.min {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (min a b) (min t u) := by
  refine ⟨m.1.min n.1,?_⟩
  rw [Scale.res_min m.1 n.1,m.2,n.2]

theorem Scalar.pow {a : G.R} {t} (m : Scalar a t) (n : ℕ) :
    Scalar (a ^ n) (t ^ n) := by
  refine ⟨m.1.pow _,?_⟩
  rw [Scale.res_pow m.1,m.2]

theorem Scalar.neg {a : G.R} {t} (m : Scalar a t) :
    Scalar (-a) (-t) := by
  refine ⟨m.1.neg,?_⟩
  rw [Scale.res_neg,m.2]

end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
