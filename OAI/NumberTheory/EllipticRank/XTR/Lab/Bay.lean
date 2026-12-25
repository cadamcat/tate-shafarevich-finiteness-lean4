-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

namespace Ray

/-- Opposed, with mild second moments. -/
structure Opp (p : G.R) (X X' : E.Ray) : Prop where
  fst : X.Mild p
  snd : X'.Mild p
  cancel : X + X' ≈ᵣ[p] 0

/-- Z splits along the axis (X,X'). -/
def Splits (p : G.R) (Z X X' : E.Ray) :=
  Z.pair X + Z.pair X' =ₐ[p] 0

theorem super (X Y Z : E.Ray) : X.pair Y + X.pair Z ≤ X.pair (Y + Z) := by
  rw [X.pair_comm,X.pair_comm,X.pair_comm]
  exact Y.pair_super ..

theorem Splits.symm (h : Splits p Z X X') : Splits p Z X' X := by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q3 := @Scale.instIsStrictOrderedRingR G
                                                                   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                                   let q5 := pair Z X' + pair Z X
                                                                   let q6 := q5 - 0
                                                                   let q7 := pair Z X + pair Z X'
                                                                   let q8 := q7 - 0
                                                                   let q9 := Tropic.Step.one q4
                                                                   let q10 := Tropic.Step.zero q4
                                                                   let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q9) (Tropic.fork q4 2 (fun h => q6) fun h =>
                                                                                                      pair Z X')) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => pair Z X) fun h => q5) (Tropic.fork q4 6 (fun h => q10) fun h => q7)) }
                                                                   have q12 := Tropic.spot_intro q4 q11 3 (pair Z X') 15 rfl rfl
                                                                   have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 (pair Z X) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q5 15 rfl rfl) (@Eq.refl (Scale.R G) q5)
                                                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q5 15 rfl rfl)
                                                                     (Tropic.Op.subRow q4 q5 q10)
                                                                   have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 q7 15 rfl rfl)
                                                                     (Tropic.Op.subRow q4 q7 q10)
                                                                   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (Tropic.spot_intro q4 q11 4 (pair Z X) 15 rfl rfl) _ _ q12 q7 _
                                                                     (@Tropic.spot_intro q4 q11 7 q7 15 rfl rfl) rfl)) _ q16
                                                                   have q18 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                                                                   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 q8) (@Iff.refl _) h
                                                                   have q30 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                   have q32 := fun (q1 : ¬Splits p Z X' X) => have q22 := (fun (q21 : ¬Tropic.Cmp q4 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :);
                                                                     have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (fun (q2 : ¬Tropic.Cmp q4
                                                                     (Tropic.Step.two q4) q6 q8) => have q19 := (Tropic.Lin.ofSmall q4 q11 false q6 true q8 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) q2 :);
                                                                     have q20 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q19 :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot
                                                                     (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) q20 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q26) q24 :); have q28 := (Tropic.Mag.weak q4 q11 p p q9 (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q6
                                                                     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q11 2 q6 15 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q4 p) :);
                                                                     have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) (Classical.byContradiction q26) q24
                                                                     (Tropic.Mag.twoMark q4 p) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) _ _
                                                                     (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q23 q27 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :)
                                                                   exact Classical.byContradiction q32)

theorem Splits.eq (h : Splits p Z X X') : X.pair Z + X'.pair Z =ₐ[p] 0 := by
  rw [X.pair_comm,X'.pair_comm]; exact h

theorem Opp.symm (h : Opp p X X') : Opp p X' X :=
  ⟨h.snd,h.fst, X.plus_comm X' ▸ h.cancel⟩

theorem Opp.upper (h : Opp p X X') (mz : Z.Mild p) :
    Z.pair X + Z.pair X' ≤ₐ[p] 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := pair Z X + pair Z X'
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := q2 - 0
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q5
   let q9 := Tropic.Op.sub q5 q7 q8
   let q10 := pair Z (X + X') - pair Z 0
   let q11 := Tropic.Step.one q5
   let q12 := Tropic.Op.sub q5 q2 (pair Z (X + X'))
   let q13 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q11) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => q9) fun h => q6))) (Tropic.fork q5 7
     (Tropic.fork q5 5 (fun h => q8) (Tropic.fork q5 6 (fun h => q2) fun h => Tropic.Op.sub q5 q7 q6)) (Tropic.fork q5 8 (fun h => q12) (Tropic.fork q5 9 (fun h => pair Z (X + X')) fun h => pair Z 0))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 4 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q13 6 q2 23 rfl rfl) (Tropic.Op.subRow q5 q2 q8)
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q13 7 _ 23 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 23 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q9 _ (@Tropic.spot_intro q5 q13 3 q9 23 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 5 q8 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 2 q7 23 rfl rfl)
     (@Tropic.Op.subRow q5 q7 q8))) _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.radd q5 q13 q12 _ (@Tropic.spot_intro q5 q13 8 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 6 q2 23 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 0 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q18 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q8)
   have q20 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q13 5 q8 23 rfl rfl) q19
   have q21 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q20 2
   let q24 := Tropic.Step.two q5
   have q25 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q9 _ (@Tropic.spot_intro q5 q13 3 q9 23 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 5 q8 23 rfl rfl) q7 _
     (Tropic.spot_intro q5 q13 2 q7 23 rfl rfl) (@Tropic.Op.subRow q5 q7 q8)))
   have q26 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q13 5 q8 23 rfl rfl) rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q5 p q11 q10) (@Iff.refl _) (Near.pair_r (cancel h) mz)
   have q40 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 (pair Z (X + X'))) (@super G κ C E Z X X')
   have q41 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q13 8 q12 23 rfl rfl) q40
   have q42 := Tropic.spot_intro q5 q13 10 (pair Z 0) 23 rfl rfl
   have q43 := Tropic.Step.of_zero q5 (pair Z 0) true (@pair_zero G κ C E Z)
   have q58 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
   have q60 := fun (q1 : ¬AlmostLE p q2 0) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 p q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (Tropic.Step.cmp_z _ _ _ _ q31) :); have q34 := (fun (q23 : ¬Tropic.Cmp q5 q24 q7 q9) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 3 q9 23 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 5)) q26 (Tropic.Pack.spot (Nat.pow 23 3)) q27 :); (Tropic.Lin.finish q5 q13 false q7 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q13 2 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
     (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q5 q13 _ 23 rfl rfl) q32 :) :); have q36 := (fun (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) q32 (Tropic.Op.maxComp q5 q6 q8 q22) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro q5 q13 7 _ 23 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q38 :); have q51 := (fun (q48 : Tropic.Good q5 true true q9) =>
     have q49 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q48 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 q49 :) :); have q53 := (fun (q3 : ¬Tropic.Promo q5 true q9 q10) =>
     have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 23 rfl rfl) q3 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q42 q43)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q44 :); have q46 := (Tropic.Lin.plus q5 q13 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q41 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q39) _ q46 :); (Tropic.Lin.finish q5 q13 true q9 true (Tropic.Pack.spot (Nat.pow 23 3))
     (@Tropic.spot_intro q5 _ 3 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
     (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) q47 0 (@Tropic.checked q5 q13 _ 23 rfl rfl) q51 :) :);
     have q54 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 23 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q5 p) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _
     (@Tropic.Mag.plus q5 q13 p _ (@Tropic.Mag.weak q5 q13 p q24 q7 _ (Tropic.spot_intro q5 q13 2 q7 23 rfl rfl) q9 _ (Tropic.spot_intro q5 q13 3 q9 23 rfl rfl) (Classical.byContradiction q34) q32 (@Tropic.Mag.twoMark q5 p)) _
     (@Tropic.Mag.weak q5 q13 p q24 q9 _ (Tropic.spot_intro q5 q13 3 q9 23 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 0 q10 23 rfl rfl) q54 q55 (@Tropic.Mag.twoMark q5 p))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q11 23 rfl rfl) q31 (Tropic.Step.cmp_link _ q24 _ _ q54 q55) _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
   exact Classical.byContradiction q60)

theorem Splits.add (u : Opp p X X') (mx : Y.Mild p) (mz : Z.Mild p)
    (a : Splits p Y X X') (b : Splits p Z X X') :
    Splits p (Y + Z) X X' := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := pair (Y + Z) X + pair (Y + Z) X' - 0
   let q7 := pair Z X + pair Z X' - 0
   let q8 := Tropic.Op.sub q4 (pair Y X + pair Z X) (pair (Y + Z) X)
   let q9 := Tropic.Op.sub q4 (pair Y X' + pair Z X') (pair (Y + Z) X')
   let q10 := pair Y X + pair Y X' - 0
   let q11 := max q6 0
   let q12 : (Tropic.Basis q4) := { base := 41, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => pair
                                      (Y + Z) X) fun h => pair (Y + Z) X'))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => pair (Y + Z) X + pair (Y + Z) X') fun h => Tropic.Step.zero q4) (Tropic.fork q4 7 (fun h => pair Y X)
                                      (Tropic.fork q4 8 (fun h => pair Z X) fun h => pair Y X + pair Z X)))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q8) fun h => pair Y X') (Tropic.fork q4 12 (fun h => pair Z X')
     (Tropic.fork q4 13 (fun h => pair Y X' + pair Z X') fun h => q9))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => pair Y X + pair Y X') fun h => q10) (Tropic.fork q4 17 (fun h => pair Z X + pair Z X') (Tropic.fork q4 18 (fun h => q11)
     fun h => Tropic.Op.sub q4 q11 q6)))) }
   have q13 := Tropic.spot_intro q4 q12 3 (pair (Y + Z) X) 41 rfl rfl
   have q14 := Tropic.spot_intro q4 q12 4 (pair (Y + Z) X') 41 rfl rfl
   have q15 := Tropic.spot_intro q4 q12 5 (pair (Y + Z) X + pair (Y + Z) X') 41 rfl rfl
   have q16 := @Eq.refl (Scale.R G) (pair (Y + Z) X + pair (Y + Z) X')
   have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q12 q6 _ (@Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 6 _ 41 rfl rfl) _ _ q15 (@Tropic.Op.subRow q4 _ _))
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16) _ q17
   have q19 := Tropic.spot_intro q4 q12 9 (pair Y X + pair Z X) 41 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 7 (pair Y X) 41 rfl rfl) _ _ (Tropic.spot_intro q4 q12 8 (pair Z X) 41 rfl rfl) _ _ q19 rfl
   have q21 := Tropic.spot_intro q4 q12 11 (pair Y X') 41 rfl rfl
   have q22 := Tropic.spot_intro q4 q12 12 (pair Z X') 41 rfl rfl
   have q23 := Tropic.spot_intro q4 q12 13 (pair Y X' + pair Z X') 41 rfl rfl
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q8 _ (@Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) _ _ q13 _ _ q19 (@Tropic.Op.subRow q4 _ _))) _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 rfl)
   have q25 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q24)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q9 _ (@Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) _ _ q14 _ _ q23 (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q12 _
     (@Tropic.Lin.radd q4 q12 _ _ (Tropic.spot_intro q4 q12 7 (pair Y X) 41 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q4 q12 15 _ 41 rfl rfl) rfl))
   have q27 := Tropic.spot_intro q4 q12 6 (Tropic.Step.zero q4) 41 rfl rfl
   have q28 := Tropic.spot_intro q4 q12 15 (pair Y X + pair Y X') 41 rfl rfl
   have q29 := Tropic.Op.subRow q4 (pair Y X + pair Y X') (Tropic.Step.zero q4)
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) _ _ q27 _ _ q28 q29
   have q31 := Tropic.spot_intro q4 q12 17 (pair Z X + pair Z X') 41 rfl rfl
   have q32 := Tropic.Op.subRow q4 (pair Z X + pair Z X') (Tropic.Step.zero q4)
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) _ _ q27 _ _ q31 q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (Tropic.spot_intro q4 q12 8 (pair Z X) 41 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro q4 q12 17 _ 41 rfl rfl) rfl)) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q34)
   have q36 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q35)
   have q38 := Tropic.spot_intro q4 q12 1 (Tropic.Step.one q4) 41 rfl rfl
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 19 _ 41 rfl rfl) q6 _ (@Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q11 _ (@Tropic.spot_intro q4 q12 18 q11 41 rfl rfl)
     (@Tropic.Op.subRow q4 q11 q6))) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.rzNeg q4 q12 _ q20) _ (@Tropic.Lin.radd q4 q12 q8 _ (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) _ _ q13 _ _ q19 (@Tropic.Op.subRow q4 _ _)))
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.rzNeg q4 q12 _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16)) _ (@Tropic.Lin.radd q4 q12 q6 _ (@Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) _ _ q27 _ _ q15
     (@Tropic.Op.subRow q4 _ _))) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 rfl)) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 q9 _ (@Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) _ _ q14 _ _ q23
     (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q12 _ _ (Tropic.spot_intro q4 q12 7 (pair Y X) 41 rfl rfl) _ _ q21 _ _ q28 rfl))
   have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.rzNeg q4 q12 _ q30) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (Tropic.spot_intro q4 q12 8 (pair Z X) 41 rfl rfl) _ _ q22 _ _ q31 rfl) _
     (@Tropic.Lin.rzNeg q4 q12 _ q33)))
   have q44 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q43)
   have q45 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
   have q49 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) q7) (@Iff.refl _) b
   have q58 := Tropic.Op.leSub q4 (pair Y X' + pair Z X') (pair (Y + Z) X')
   have q59 := @Iff.mp _ (Tropic.Good q4 true true q9) q58 (@pair_super G κ C E Y Z X')
   have q60 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q59
   have q61 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q12 19 _ 41 rfl rfl) (Tropic.Op.maxX q4 q6 (Tropic.Step.zero q4))
   have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 19)) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))) q60
   have q83 := Tropic.Lin.ofGood _ _ false q6 true _ _ q27 rfl
   have q95 := Tropic.Op.leSub q4 (pair Y X + pair Z X) (pair (Y + Z) X)
   have q96 := @Iff.mp _ (Tropic.Good q4 true true q8) q95 (@pair_super G κ C E Y Z X)
   have q97 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q96
   have q98 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q4 q12 19 _ 41 rfl rfl) (Tropic.Op.maxX q4 q6 (Tropic.Step.zero q4))
   have q99 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 19)) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) q97
   have q132 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))) 41 rfl rfl
   have q134 := fun (q1 : ¬Splits p (Y + Z) X X') => have q48 := (fun (q47 : ¬Tropic.Cmp q4 p (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q47) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48)
     (Tropic.Step.cmp_z _ _ _ _ q49) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.rootMark q4 p) :);
     have q81 := (fun (q37 : Tropic.Cmp q4 q5 q6 q8) => have q55 := (fun (q46 : Tropic.Promo q4 true q8 q11) => have q51 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_link _ _ _ _ q37 q50) :);
     have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q5 q6 _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q8 _ (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q37 q50
     (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q8 _ (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 18 q11 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_link _ _ _ _ q37 q50)
     (@Tropic.Mag.twoMark q4 p))) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 18 q11 41 rfl rfl) _ _ q38 (@Iff.mp _ _ (@Iff.refl _) (@Opp.upper G κ C E p X X' _ u (@Mild.add G κ C E Y Z p mx mz))) q51 _ q53
     (@Tropic.checked q4 q12 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 18 q11 41 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 41 6)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q27 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q56 :); have q67 := (fun (q63 : Tropic.Promo q4 false q8 q10) => have q64 := (Tropic.Step.cmp_link _ q5 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q63) (Tropic.Step.cmp_link _ _ _ _ q37 q50) :); have q65 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q5 q6 _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q8 _
     (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q37 q50 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q8 _ (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q10 _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q63) (Tropic.Step.cmp_link _ _ _ _ q37 q50) (@Tropic.Mag.twoMark q4 p))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) _ _ q38 (@Iff.mp _ _
     (@Iff.refl _) a) q64 _ q65 (@Tropic.checked q4 q12 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) q67 :); have q74 := (fun
     (q72 : Tropic.Good q4 true false q8) => have q73 := (Tropic.Step.sign_zero _ _ q72 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@pair_super G κ C E Y Z X)) :); (Tropic.Step.cmp_link _ _ _ _ q37 q50 q73 :) :); have q76 := (fun
     (q39 : ¬Tropic.Promo q4 false q8 q7) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) q39 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 16)) q68 (Tropic.Pack.spot
     (Nat.pow 41 0)) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q57) _ (Tropic.Lin.plus _ _ _ _ _ q62 _ q70) :); (Tropic.Lin.finish q4 q12 true q8 false (Tropic.Pack.spot (Nat.pow 41 10))
     (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3))
     (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11))
     (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 0))))) q71 0 (@Tropic.checked q4 q12 _ 41 rfl rfl) q74 :) :);
     have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76) :); have q78 := (Tropic.Step.cmp_link _ q5 _ _ q77 (Tropic.Step.cmp_link _ _ _ _ q37 q50) :); have q79 := (Tropic.Mag.plus _ _ _ _ q52 _
     (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q5 q6 _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q8 _ (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q37 q50 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q8 _
     (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q7 _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) q77 (Tropic.Step.cmp_link _ _ _ _ q37 q50) (@Tropic.Mag.twoMark q4 p))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) _ _ q38 (@Iff.mp _ _ (@Iff.refl _) b) q78 _ q79 (@Tropic.checked q4 q12 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q12 10 q8 41 rfl rfl) q81 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))) q83 (Tropic.Pack.spot (Nat.pow 41 10)) q82 :); have q118 := (fun
     (q85 : Tropic.Cmp q4 q5 q6 q9) => have q91 := (fun (q87 : Tropic.Promo q4 true q9 q11) => have q88 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q87) (Tropic.Step.cmp_link _ _ _ _ q85 q50) :);
     have q89 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q5 q6 _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q85 q50
     (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q9 _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 18 q11 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q87) (Tropic.Step.cmp_link _ _ _ _ q85 q50)
     (@Tropic.Mag.twoMark q4 p))) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 18 q11 41 rfl rfl) _ _ q38 (@Iff.mp _ _ (@Iff.refl _) (@Opp.upper G κ C E p X X' _ u (@Mild.add G κ C E Y Z p mx mz))) q88 _ q89
     (@Tropic.checked q4 q12 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 18 q11 41 rfl rfl) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 41 6)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q12 _ q9 _
     (Tropic.Lin.rzPlus _ _ _ q41 _ q43)) _ q93 :); have q104 := (fun (q100 : Tropic.Promo q4 false q9 q10) => have q101 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100) (Tropic.Step.cmp_link _ _ _ _ q85 q50) :);
     have q102 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q5 q6 _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q85 q50
     (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q9 _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q10 _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q100) (Tropic.Step.cmp_link _ _ _ _ q85 q50)
     (@Tropic.Mag.twoMark q4 p))) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) _ _ q38 (@Iff.mp _ _ (@Iff.refl _) a) q101 _ q102 (@Tropic.checked q4 q12 _ 41 rfl rfl) :);
     (Tropic.Mag.finish _ _ q103 :) :); have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) q104 :); have q111 := (fun (q109 : Tropic.Good q4 true false q9) => Tropic.Step.cmp_link _ _ _ _ q85 q50
     (Tropic.Step.sign_zero _ _ q109 q59) :); have q113 := (fun (q86 : ¬Tropic.Promo q4 false q9 q7) => have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) q86 :); have q107 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 41 16)) q105 (Tropic.Pack.spot (Nat.pow 41 0)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ q94 _ (Tropic.Lin.plus _ _ _ _ _ q99 _ q107) :); (Tropic.Lin.finish q4 q12 true q9 false (Tropic.Pack.spot
     (Nat.pow 41 14)) (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot
     (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 0))))) q108 0
     (@Tropic.checked q4 q12 _ 41 rfl rfl) q111 :) :); have q114 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113) :); have q115 := (Tropic.Step.cmp_link _ q5 _ _ q114 (Tropic.Step.cmp_link _ _ _ _ q85 q50) :);
     have q116 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p q5 q6 _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q85 q50
     (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q9 _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q7 _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) q114 (Tropic.Step.cmp_link _ _ _ _ q85 q50) (@Tropic.Mag.twoMark q4 p))) :);
     have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) _ _ q38 q49 q115 _ q116 (@Tropic.checked q4 q12 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
     have q119 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 14 q9 41 rfl rfl) q118 :); have q122 := (fun (q120 : Tropic.Cmp q4 q5 q6 q10) => have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) _ _ q38 (@Iff.mp _ _ (@Iff.refl _) a) (Tropic.Step.cmp_link _ _ _ _ q120 q50) _ (@Tropic.Mag.plus q4 q12 p _ q52 _ (@Tropic.Mag.weak q4 q12 p q5 q6 _
     (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) q10 _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) q120 q50 (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q12 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :) :);
     have q123 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 16 q10 41 rfl rfl) q122 :); have q129 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q7) => have q124 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) q2 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q124 :);
     have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 14)) q119 _ q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q84) _ q126 :); (Tropic.Lin.finish q4 q12 false q6 true (Tropic.Pack.spot
     (Nat.pow 41 2)) (@Tropic.spot_intro q4 _ 2 q6 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot
     (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11))
     (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14))
     (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))))) q127 0 (@Tropic.checked q4 q12 _ 41 rfl rfl) q50 :) :);
     have q130 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q129) q50 :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 41 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl)
     (Classical.byContradiction q129) q50 (Tropic.Mag.twoMark q4 p) :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q7 41 rfl rfl) _ _ q38 q49 q130 _ (Tropic.Mag.plus _ _ _ _ q52 _ q131) q132 :);
     (Tropic.Mag.finish _ _ q133 :)
   exact Classical.byContradiction q134)

theorem add_length (X Y : E.Ray) : X.d2 (X + Y) = Y.energy := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (X.val w) (X.val w + Y.val w) ^ 2 = Flag.pair (Y.val w) (Y.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.same (@stat_d2 G κ C E X (X + Y)) (@stat_energy G κ C E Y) (id q0))); intro w; 
                    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (x - (x + y)) ^ 2 = y * y from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                        have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                        have q3 := Stage.eq (Stage.Eval.d q1 (Stage.Eval.add q1 q2)) (Stage.Eval.pair q2 q2)
                        exact Stage.finish _ q3 q0)); intros; ring

theorem Opp.self (h : Opp p X X') : Splits p X X X' := by
  have g := h.symm.cancel.pair_l h.fst
  rw [zero_pair,X'.sum_pair,X'.pair_comm] at g
  unfold energy at g; (set_option backward.isDefEq.respectTransparency false in
                       have q3 := @Scale.instIsStrictOrderedRingR G
                       let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                       let q5 := pair X X + pair X X'
                       let q6 := q5 - 0
                       let q7 := pair X X' + pair X X
                       let q8 := q7 - 0
                       let q9 := Tropic.Step.one q4
                       let q10 := Tropic.Step.zero q4
                       let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q9) (Tropic.fork q4 2 (fun h => q6) fun h => pair X X)) (Tropic.fork q4 5
                         (Tropic.fork q4 4 (fun h => pair X X') fun h => q5) (Tropic.fork q4 6 (fun h => q10) fun h => q7)) }
                       have q12 := Tropic.spot_intro q4 q11 4 (pair X X') 15 rfl rfl
                       have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 3 (pair X X) 15 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q4 q11 5 q5 15 rfl rfl) (@Eq.refl (Scale.R G) q5)
                       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 q10)
                       have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 q7 15 rfl rfl) (Tropic.Op.subRow q4 q7 q10)
                       have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ q12 _ _ (Tropic.spot_intro q4 q11 3 (pair X X) 15 rfl rfl) q7 _ (@Tropic.spot_intro q4 q11 7 q7 15 rfl rfl) rfl)) _ q16
                       have q18 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                       have q23 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 q8) (@Iff.refl _) g
                       have q30 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                       have q32 := fun (q1 : ¬Splits p X X X') => have q22 := (fun (q21 : ¬Tropic.Cmp q4 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22)
                         (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q8) => have q19 := (Tropic.Lin.ofSmall q4 q11 false q6 true q8 (Tropic.Pack.spot (Nat.pow 15 0))
                         (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) q2 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q19 :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot
                         (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                         (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 15 0)))) q20 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q24 :); have q28 := (Tropic.Mag.weak q4 q11 p p q9 (Tropic.Pack.spot
                         (Nat.pow 15 1)) (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q11 2 q6 15 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23)
                         (Tropic.Mag.rootMark q4 p) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) (Classical.byContradiction q26) q24
                         (Tropic.Mag.twoMark q4 p) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q23 q27 _
                         (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :)
                       exact Classical.byContradiction q32)

theorem Opp.energy (h : Opp p X X') : X.energy =ₐ[p] X'.energy := by
  unfold Ray.energy
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := pair X X - pair X' X'
   let q7 := pair X' X' + pair X' X - 0
   let q8 := Tropic.Step.one q4
   let q9 := pair X X + pair X X'
   let q10 := q9 - 0
   let q11 := Tropic.Op.sub q4 (pair X X') (pair X' X)
   let q12 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q8) fun h => q6)) (Tropic.fork q4 3 (fun h => pair X' X') (Tropic.fork q4 4 (fun h =>
                                      pair X X) fun h => pair X X'))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q9) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 9 (fun h => pair X' X)
     (Tropic.fork q4 10 (fun h => pair X' X' + pair X' X) fun h => q11))) }
   have q13 := Tropic.spot_intro q4 q12 5 (pair X X') 23 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 4 (pair X X) 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) (@Eq.refl (Scale.R G) q9)
   have q15 := Tropic.spot_intro q4 q12 8 (Tropic.Step.zero q4) 23 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) (Tropic.Op.subRow q4 q9 (Tropic.Step.zero q4))
   have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 q7 _ (@Tropic.spot_intro q4 q12 0 q7 23 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 11 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 23 rfl rfl) _ _ q13 (@Tropic.Op.subRow q4 _ _)))
   have q20 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q24 := @Iff.mp _ (¬Tropic.Cmp q4 p q8 q7) (@Iff.refl _) (self (symm h))
   have q26 := @Iff.mp _ (¬Tropic.Cmp q4 p q8 q10) (@Iff.refl _) (self h)
   have q29 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q35 := @Iff.mp _ (Tropic.Good q4 false false q11) (Tropic.Op.eqSub q4 (pair X X') (pair X' X)) (@pair_comm G κ C E X X')
   have q36 := Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q4 q12 11 q11 23 rfl rfl) q35
   have q42 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q44 := fun (q1 : ¬AlmostEq p (pair X X) (pair X' X')) => have q23 := (fun (q22 : ¬Tropic.Cmp q4 p q8 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23)
     (Tropic.Step.cmp_z _ _ _ _ q24) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q6 23 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24)
     (Tropic.Mag.rootMark q4 p) :); have q31 := (fun (q21 : Tropic.Cmp q4 q5 q6 q10) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) q21 q25
     (Tropic.Mag.twoMark q4 p) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q8 23 rfl rfl) q26 (Tropic.Step.cmp_link _ _ _ _ q21 q25) _
     (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q4 q12 false q6 false q10 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) q31 :);
     have q33 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 23 7)) q32 :); have q39 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q7) => have q34 := (Tropic.Lin.ofSmall q4 q12 false q6 true q7 (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.spot_intro q4 q12 0 q7 23 rfl rfl) q2 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q36 :);
     (Tropic.Lin.finish q4 q12 false q6 false (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
     (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 11))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 0 (@Tropic.checked q4 q12 _ 23 rfl rfl) q25 :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q25 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q7 23 rfl rfl) (Classical.byContradiction q39) q25 (Tropic.Mag.twoMark q4 p) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q8 23 rfl rfl) q24 q40 _ (Tropic.Mag.plus _ _ _ _ q27 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :)
   exact Classical.byContradiction q44)

theorem Opp.translate (h : Opp p X X') (m : Y.Mild p) (s : Splits p Y X X') :
    Y + X + X' ≈ᵣ[p] Y := by
  have a := (Y + X).sharp_self X' Y
  rw [Y.add_length] at a
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Y + X
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := d2 (q2 + X') Y
   let q7 := Ray.energy X - Ray.energy X'
   let q8 := pair q2 X'
   let q9 := Tropic.Step.one q5
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q11 := Tropic.Op.sub q5 q6 (Ray.energy X + Ray.energy X' + 2 * (q8 - pair Y X'))
   let q12 := pair q2 X + q8 - 0
   let q13 := Tropic.Step.zero q5
   let q14 := max q12 0
   let q15 := pair Y X + Ray.energy X
   let q16 := pair Y X + pair Y X'
   let q17 := q16 - 0
   let q18 : (Tropic.Basis q5) := { base := 75, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q9) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => Ray.energy X) fun h =>
                                      Ray.energy X'))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Ray.energy X + Ray.energy X') (Tropic.fork q5 6 (fun h => q8 - pair Y X') fun h => pair Y X')) (Tropic.fork q5 8 (fun h => q8)
                                      (Tropic.fork q5 9 (fun h => 2 * (q8 - pair Y X')) fun h => Ray.energy X + Ray.energy X' + 2 * (q8 - pair Y X'))))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => q11)
     (Tropic.fork q5 12 (fun h => pair q2 X) fun h => pair q2 X + q8)) (Tropic.fork q5 14 (fun h => q12) (Tropic.fork q5 15 (fun h => q13) fun h => Tropic.Op.sub q5 q14 q12))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q14)
     (Tropic.fork q5 18 (fun h => pair Y X) fun h => q15)) (Tropic.fork q5 20 (fun h => Tropic.Op.sub q5 (pair q2 X) q15) (Tropic.fork q5 21 (fun h => q16) fun h => q17)))) }
   have q19 := Tropic.spot_intro q5 q18 6 (q8 - pair Y X') 75 rfl rfl
   have q20 := Tropic.spot_intro q5 q18 7 (pair Y X') 75 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro q5 q18 8 q8 75 rfl rfl) (Tropic.Op.subRow q5 q8 (pair Y X'))
   have q22 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) 2
   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 9 _ 75 rfl rfl) _ _ q19 1 2 (@Tropic.Op.scaleMul q5 _ _ _ 1 2 rfl (@Tropic.Op.castRow q5 2)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 75 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
   have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 12 _ 75 rfl rfl) q8 _ (Tropic.spot_intro q5 q18 8 q8 75 rfl rfl) _ _
     (@Tropic.spot_intro q5 q18 13 _ 75 rfl rfl) rfl)) 2
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q18 q11 _ (@Tropic.spot_intro q5 q18 11 q11 75 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 10 _ 75 rfl rfl) q6 _ (@Tropic.spot_intro q5 q18 2 q6 75 rfl rfl)
     (@Tropic.Op.subRow q5 q6 _)) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 5 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 9 _ 75 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 10 _ 75 rfl rfl) rfl) _ q26
   have q28 := Tropic.spot_intro q5 q18 16 (Tropic.Op.sub q5 q14 q12) 75 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ (Tropic.spot_intro q5 q18 14 q12 75 rfl rfl) _ _ (Tropic.spot_intro q5 q18 17 q14 75 rfl rfl) (Tropic.Op.subRow q5 q14 q12)
   have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) 2
   have q31 := Tropic.spot_intro q5 q18 18 (pair Y X) 75 rfl rfl
   have q32 := Tropic.spot_intro q5 q18 3 (Ray.energy X) 75 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ (Tropic.spot_intro q5 q18 19 q15 75 rfl rfl) (@Eq.refl (Scale.R G) q15)
   have q34 := Tropic.Lin.rzNeg q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19)))) q33
   have q35 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzTimes _ _ _ q34 2)
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q18 _ (@Tropic.Lin.radd q5 q18 q12 _ (@Tropic.spot_intro q5 q18 14 q12 75 rfl rfl) q13 _ (@Tropic.spot_intro q5 q18 15 q13 75 rfl rfl) _ _
     (@Tropic.spot_intro q5 q18 13 _ 75 rfl rfl) (@Tropic.Op.subRow q5 _ q13)) 2) _ q35
   have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 20 _ 75 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 19 q15 75 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 12 _ 75 rfl rfl)
     (@Tropic.Op.subRow q5 _ q15))) 2
   have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzTimes q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ q31 _ _ q20 q16 _ (@Tropic.spot_intro q5 q18 21 q16 75 rfl rfl) rfl) 2)
   have q39 := Tropic.Lin.radd q5 q18 q17 (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.spot_intro q5 q18 22 q17 75 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.spot_intro q5 q18 15 q13 75 rfl rfl) q16 (Tropic.Pack.spot
     (Nat.pow 75 21)) (Tropic.spot_intro q5 q18 21 q16 75 rfl rfl) (Tropic.Op.subRow q5 q16 q13)
   have q40 := Tropic.Lin.rzNeg q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21)))) q39
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q40 2) _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q7 _ (@Tropic.spot_intro q5 q18 0 q7 75 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 4 _ 75 rfl rfl) _ _ q32
     (@Tropic.Op.subRow q5 _ _)))
   have q42 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q41)
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27) _ q42
   have q44 := @Iff.mp _ (Tropic.Good q5 true true q11) (@Tropic.Op.leSub q5 q6 _) a
   have q45 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q18 11 q11 75 rfl rfl) q44
   have q47 := @Iff.mp _ (¬Tropic.Cmp q5 p q9 q14) (@Iff.refl _) (upper h (Mild.add m (fst h)))
   have q50 := @Iff.mp _ (¬Tropic.Cmp q5 p q9 q7) (@Iff.refl _) (energy h)
   let q52 := Tropic.Step.two q5
   have q59 := Tropic.Lin.ofZero _ _ true q6 _ q43
   have q60 := Tropic.Lin.ofGood _ _ true q6 false _ _ q28 (Tropic.Op.maxX q5 q12 q13)
   have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 16)) q60 2
   have q62 := Tropic.spot_intro q5 q18 20 (Tropic.Op.sub q5 (pair q2 X) q15) 75 rfl rfl
   have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q15) (@sum_pair G κ C E Y X))
   have q64 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q62 q63) 2
   have q65 := Tropic.Lin.plus q5 q18 true q6 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 16)) 2) q61 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 20)) 2) q64
   have q84 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))))) 75 rfl rfl
   have q86 := fun (q1 : ¬Near p (q2 + X') Y) => have q49 := (fun (q48 : ¬Tropic.Cmp q5 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q48) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49)
     (Tropic.Step.cmp_z _ _ _ _ q50) :); have q55 := (fun (q46 : Tropic.Promo q5 true q6 q14) => have q53 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) q51 :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q18 17 q14 75 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q9 75 rfl rfl) q47 q53 _ (@Tropic.Mag.plus q5 q18 p _ (@Tropic.Mag.weak q5 q18 p p q9 _ (Tropic.spot_intro q5 q18 1 q9 75 rfl rfl) q6 _
     (@Tropic.spot_intro q5 q18 2 q6 75 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 q18 p q52 q6 _ (@Tropic.spot_intro q5 q18 2 q6 75 rfl rfl) q14 _
     (Tropic.spot_intro q5 q18 17 q14 75 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) q51 (@Tropic.Mag.twoMark q5 p))) (@Tropic.checked q5 q18 _ 75 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :);
     have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 17 q14 75 rfl rfl) q55 :); have q57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))) q56 2 :);
     have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))) q45 _ q57 :); have q69 := (fun (q66 : Tropic.Promo q5 false q6 q17) => have q67 := (Tropic.Step.cmp_link _ q52 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q66) q51 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 22 q17 75 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q9 75 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) s) q67 _
     (@Tropic.Mag.plus q5 q18 p _ (@Tropic.Mag.weak q5 q18 p p q9 _ (Tropic.spot_intro q5 q18 1 q9 75 rfl rfl) q6 _ (@Tropic.spot_intro q5 q18 2 q6 75 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q50)
     (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 q18 p q52 q6 _ (@Tropic.spot_intro q5 q18 2 q6 75 rfl rfl) q17 _ (Tropic.spot_intro q5 q18 22 q17 75 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q66) q51 (@Tropic.Mag.twoMark q5 p)))
     (@Tropic.checked q5 q18 _ 75 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 22 q17 75 rfl rfl) q69 :); have q71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 75 22)) q70 2 :); have q78 := (fun (q75 : Tropic.Good q5 true true q6) => have q76 := (Tropic.Step.sign_zero q5 q6 (@d2_nonneg G κ C E (q2 + X') Y) q75 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49)
     (Tropic.Step.cmp_z _ _ _ _ q50) q76 :) :); have q80 := (fun (q3 : ¬Tropic.Promo q5 false q6 q7) => have q72 := (Tropic.Lin.ofNotPromo q5 q18 q6 false q7 (Tropic.Pack.spot (Nat.pow 75 0))
     (Tropic.spot_intro q5 q18 0 q7 75 rfl rfl) q3 :); have q73 := (Tropic.Lin.plus q5 q18 true q6 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 22)) 2) q71 (Tropic.Pack.spot (Nat.pow 75 0)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q59 _ q58) _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q73) :); (Tropic.Lin.finish q5 q18 true q6 true (Tropic.Pack.spot (Nat.pow 75 2)) (@Tropic.spot_intro q5 _ 2 q6 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 8))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 6)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5))
     (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 11)) (Tropic.Pack.spot (Nat.pow 75 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 12)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 13))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 13)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 17))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19))))) 2)))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.spot (Nat.pow 75 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 12))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21))))) 2) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 16)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 20)) 2))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 22)) 2) (Tropic.Pack.spot (Nat.pow 75 0))))) q74 0 (@Tropic.checked q5 q18 _ 75 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q80) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q9 75 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q6 75 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q50)
     (Tropic.Mag.rootMark q5 p) :); have q83 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q5 q18 2 q6 75 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q7 75 rfl rfl) q81 q51 (Tropic.Mag.twoMark q5 p) :);
     have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 75 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q9 75 rfl rfl) q50 (Tropic.Step.cmp_link _ q52 _ _ q81 q51) _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) q84 :);
     (Tropic.Mag.finish _ _ q85 :)
   exact Classical.byContradiction q86)

/-- Linear pairing with translated sum, against a tester splitting X. -/
theorem Opp.add_pair (h : Opp p X X') (m : Y.Mild p) (n : Z.Mild p)
    (s : Splits p Y X X') (t : Splits p Z X X') :
    (Y + X).pair Z =ₐ[p] Y.pair Z + X.pair Z := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := pair (Y + X) Z - (pair Y Z + pair X Z)
   let q7 := pair X Z + pair X' Z - 0
   have q8 := Tropic.Op.subRow q4 (pair (Y + X) Z) (pair Y Z + pair X Z)
   let q9 := Tropic.Op.sub q4 (pair (Y + X) Z + pair X' Z) (pair (Y + X + X') Z)
   let q10 := pair (Y + X + X') Z - pair Y Z
   let q11 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => pair Y Z)
                                      fun h => pair X Z) (Tropic.fork q4 5 (fun h => pair Y Z + pair X Z) fun h => pair (Y + X) Z))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => pair X' Z) fun h => pair
     (Y + X) Z + pair X' Z) (Tropic.fork q4 9 (fun h => q9) fun h => pair (Y + X + X') Z)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => q10) fun h => pair X Z + pair X' Z) (Tropic.fork q4 13 (fun h => Tropic.Step.zero q4) fun h =>
     Tropic.Op.sub q4 (pair Y Z + pair X Z) (pair (Y + X) Z)))) }
   have q12 := Tropic.spot_intro q4 q11 5 (pair Y Z + pair X Z) 27 rfl rfl
   have q13 := Tropic.spot_intro q4 q11 6 (pair (Y + X) Z) 27 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 27 rfl rfl) _ _ q12 _ _ q13 q8
   have q15 := Tropic.spot_intro q4 q11 7 (pair X' Z) 27 rfl rfl
   have q16 := Tropic.spot_intro q4 q11 8 (pair (Y + X) Z + pair X' Z) 27 rfl rfl
   have q17 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q15 _ _ q16 rfl)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 27 rfl rfl) rfl)) _ q18
   have q20 := Tropic.spot_intro q4 q11 12 (pair X Z + pair X' Z) 27 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 4 (pair X Z) 27 rfl rfl) _ _ q15 _ _ q20 rfl
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q7 _ (@Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 13 _ 27 rfl rfl) _ _ q20 (@Tropic.Op.subRow q4 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.radd q4 q11 q9 _ (@Tropic.spot_intro q4 q11 9 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 10 _ 27 rfl rfl) _ _ q16 (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 11 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 10 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23)
   have q25 := Tropic.spot_intro q4 q11 13 (Tropic.Step.zero q4) 27 rfl rfl
   have q26 := Tropic.Lin.ofGood _ _ false q6 false _ _ q25 rfl
   have q27 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 27 13)) q26
   have q29 := Tropic.spot_intro q4 q11 1 (Tropic.Step.one q4) 27 rfl rfl
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 3 _ 27 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (pair X Z) 27 rfl rfl) _ _ q12 rfl)) _ (@Tropic.Lin.rzPlus q4 q11 _
     (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 14 _ 27 rfl rfl) _ _ q13 _ _ q12 (@Tropic.Op.subRow q4 _ _)) _ q17)
   have q32 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q23)
   have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
   have q34 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q33)
   have q38 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) q7) (@Iff.refl _) (Splits.eq t)
   have q48 := Tropic.spot_intro q4 q11 14 (Tropic.Op.sub q4 (pair Y Z + pair X Z) (pair (Y + X) Z)) 27 rfl rfl
   have q49 := Tropic.Op.leSub q4 (pair Y Z + pair X Z) (pair (Y + X) Z)
   have q50 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (pair Y Z + pair X Z) (pair (Y + X) Z))) q49 (@pair_super G κ C E Y X Z)
   have q74 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q76 := fun (q1 : ¬AlmostEq p (pair (Y + X) Z) (pair Y Z + pair X Z)) => have q37 := (fun (q36 : ¬Tropic.Cmp q4 p (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q4 q11 2 q6 27 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38)
     (Tropic.Mag.rootMark q4 p) :); have q61 := (fun (q28 : Tropic.Cmp q4 q5 q6 q9) => have q44 := (fun (q35 : Tropic.Promo q4 true q9 q10) => have q40 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35)
     (Tropic.Step.cmp_link _ _ _ _ q28 q39) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q4 q11 p _ (@Tropic.Mag.weak q4 q11 p q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 27 rfl rfl) q9 _
     (Tropic.spot_intro q4 q11 9 q9 27 rfl rfl) q28 q39 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q11 p q5 q9 _ (Tropic.spot_intro q4 q11 9 q9 27 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 11 q10 27 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q35) (Tropic.Step.cmp_link _ _ _ _ q28 q39) (@Tropic.Mag.twoMark q4 p))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 11 q10 27 rfl rfl) _ _ q29 (@Iff.mp _ _ (@Iff.refl _)
     (@Near.pair_l G κ C E _ Y Z p (@translate G κ C E p X X' Y h m s) n)) q40 _ q42 (@Tropic.checked q4 q11 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 11 q10 27 rfl rfl) q44 :); have q54 := (fun (q52 : Tropic.Good q4 true false q9) => have q53 := (Tropic.Step.sign_zero _ _ q52 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@pair_super G κ C E _ X' Z)) :);
     (Tropic.Step.cmp_link _ _ _ _ q28 q39 q53 :) :); have q56 := (fun (q30 : ¬Tropic.Promo q4 false q9 q7) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) q30 :);
     have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q45 (Tropic.Pack.spot (Nat.pow 27 0)) q46 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))
     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 q50) _ q47 :); (Tropic.Lin.finish q4 q11 true q9 false (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q4 q11 9 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
     (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q51) 0 (@Tropic.checked q4 q11 _ 27 rfl rfl) q54 :) :);
     have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ q5 _ _ q57 (Tropic.Step.cmp_link _ _ _ _ q28 q39) :); have q59 := (Tropic.Mag.plus _ _ _ _ q41 _
     (@Tropic.Mag.plus q4 q11 p _ (@Tropic.Mag.weak q4 q11 p q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 9 q9 27 rfl rfl) q28 q39 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q11 p q5 q9 _
     (Tropic.spot_intro q4 q11 9 q9 27 rfl rfl) q7 _ (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) q57 (Tropic.Step.cmp_link _ _ _ _ q28 q39) (@Tropic.Mag.twoMark q4 p))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) _ _ q29 (@Iff.mp _ _ (@Iff.refl _) (@Splits.eq G κ C E p X X' Z t)) q58 _ q59 (@Tropic.checked q4 q11 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :);
     have q62 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 9 q9 27 rfl rfl) q61 :); have q65 := (fun (q63 : Tropic.Cmp q4 q5 q6 q10) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 11 q10 27 rfl rfl) _ _ q29 (@Iff.mp _ _ (@Iff.refl _) (@Near.pair_l G κ C E _ Y Z p (@translate G κ C E p X X' Y h m s) n)) (Tropic.Step.cmp_link _ _ _ _ q63 q39) _ (@Tropic.Mag.plus q4 q11 p _ q41 _
     (@Tropic.Mag.weak q4 q11 p q5 q6 _ (Tropic.spot_intro q4 q11 2 q6 27 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 11 q10 27 rfl rfl) q63 q39 (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q11 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 11 q10 27 rfl rfl) q65 :); have q71 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q7) =>
     have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) q2 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q66 (Tropic.Pack.spot
     (Nat.pow 27 0)) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q62 _ q68 :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot (Nat.pow 27 2))
     (@Tropic.spot_intro q4 _ 2 q6 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
     (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 12)))))))) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.spot
     (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q69) 0 (@Tropic.checked q4 q11 _ 27 rfl rfl) q39 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q39 :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 2 q6 27 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) (Classical.byContradiction q71) q39 (Tropic.Mag.twoMark q4 p) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 0 q7 27 rfl rfl) _ _ q29 q38 q72 _ (Tropic.Mag.plus _ _ _ _ q41 _ q73) q74 :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

theorem opp_by_test (m : X.Mild p) (n : X'.Mild p)
    (s : Splits p X X X') (t : Splits p X' X X') : Opp p X X' := by
  refine ⟨m,n,near_zero.mpr ?_⟩
  rw [energy_add]
  unfold energy
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := pair X X + pair X' X'
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := 2 * pair X X'
   let q5 := q2 + q4
   have q7 := @Scale.instIsStrictOrderedRingR G
   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
   let q9 := Tropic.Step.two q8
   let q10 := pair X' X + pair X' X' - 0
   let q11 := Tropic.Step.one q8
   let q12 := pair X X + pair X X' - 0
   let q13 := Tropic.Step.zero q8
   let q14 := Tropic.Op.sub q8 (pair X X') (pair X' X)
   let q15 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q11) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => pair X X) fun h =>
                                      pair X' X') (Tropic.fork q8 5 (fun h => q2) fun h => q4))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => pair X X') (Tropic.fork q8 8 (fun h => pair X X + pair X X') fun h => q12)) (Tropic.fork q8 11
     (Tropic.fork q8 10 (fun h => q13) fun h => pair X' X) (Tropic.fork q8 12 (fun h => pair X' X + pair X' X') fun h => q14))) }
   have q16 := Tropic.spot_intro q8 q15 4 (pair X' X') 31 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 3 (pair X X) 31 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q8 q15 5 q2 31 rfl rfl) (@Eq.refl (Scale.R G) q2)
   have q18 := Tropic.spot_intro q8 q15 7 (pair X X') 31 rfl rfl
   have q19 := Tropic.Op.scaleMul q8 2 (pair X X') q4 1 2 rfl (Tropic.Op.castRow q8 2)
   have q20 := Tropic.Lin.rscale q8 q15 q4 (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro q8 q15 6 q4 31 rfl rfl) (pair X X') (Tropic.Pack.spot (Nat.pow 31 7)) q18 1 2 q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q20
   have q22 := Tropic.spot_intro q8 q15 8 (pair X X + pair X X') 31 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 3 (pair X X) 31 rfl rfl) _ _ q18 _ _ q22 rfl
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q2 _ (Tropic.spot_intro q8 q15 5 q2 31 rfl rfl) q4 _ (Tropic.spot_intro q8 q15 6 q4 31 rfl rfl) q5 _
     (@Tropic.spot_intro q8 q15 2 q5 31 rfl rfl) rfl)) _ q23
   have q25 := Tropic.spot_intro q8 q15 11 (pair X' X) 31 rfl rfl
   have q26 := Tropic.spot_intro q8 q15 12 (pair X' X + pair X' X') 31 rfl rfl
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q12 _ (@Tropic.spot_intro q8 q15 9 q12 31 rfl rfl) q13 _ (@Tropic.spot_intro q8 q15 10 q13 31 rfl rfl) _ _ q22 (@Tropic.Op.subRow q8 _ q13))) _
     (Tropic.Lin.radd _ _ _ _ q25 _ _ q16 _ _ q26 rfl)
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q10 _ (@Tropic.spot_intro q8 q15 0 q10 31 rfl rfl) q13 _ (@Tropic.spot_intro q8 q15 10 q13 31 rfl rfl) _ _ q26 (@Tropic.Op.subRow q8 _ q13))) _
     (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q14 _ (@Tropic.spot_intro q8 q15 13 q14 31 rfl rfl) _ _ q25 _ _ q18 (@Tropic.Op.subRow q8 _ _)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
   have q30 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q8 q15 10 q13 31 rfl rfl) (@Eq.refl (Scale.R G) q13)
   have q31 := Tropic.Lin.times q8 q15 false q5 (Tropic.Pack.spot (Nat.pow 31 10)) q30 2
   have q32 := Tropic.Lin.ofZero _ _ false q5 _ q29
   have q36 := @Iff.mp _ (¬Tropic.Cmp q8 p q11 q10) (@Iff.refl _) t
   have q38 := @Iff.mp _ (¬Tropic.Cmp q8 p q11 q12) (@Iff.refl _) s
   have q41 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q46 := @Iff.mp _ (Tropic.Good q8 false false q14) (Tropic.Op.eqSub q8 (pair X X') (pair X' X)) (@pair_comm G κ C E X X')
   have q47 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q8 q15 13 q14 31 rfl rfl) q46
   have q55 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q57 := fun (q1 : ¬Much p q5 1) => have q35 := (fun (q34 : ¬Tropic.Cmp q8 p q11 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35)
     (Tropic.Step.cmp_z _ _ _ _ q36) :); have q39 := (Tropic.Mag.weak q8 q15 p p q11 (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q8 q15 1 q11 31 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.spot_intro q8 q15 2 q5 31 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.rootMark q8 p) :); have q43 := (fun (q33 : Tropic.Cmp q8 q9 q5 q12) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q15 2 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 9 q12 31 rfl rfl) q33 q37 (Tropic.Mag.twoMark q8 p) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 9 q12 31 rfl rfl) _ _
     (Tropic.spot_intro q8 q15 1 q11 31 rfl rfl) q38 (Tropic.Step.cmp_link _ _ _ _ q33 q37) _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q41 :); (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofSmall q8 q15 false q5 false q12
     (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro q8 q15 9 q12 31 rfl rfl) q43 :); have q52 := (fun (q6 : ¬Tropic.Cmp q8 q9 q5 q10) => have q45 := (Tropic.Lin.ofSmall q8 q15 false q5 false q10 (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.spot_intro q8 q15 0 q10 31 rfl rfl) q6 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q45 (Tropic.Pack.spot (Nat.pow 31 13)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 31 9)) q44 _ q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q31) _ q49 :); (Tropic.Lin.finish q8 q15 false q5 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q8 _ 2 q5 31 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
     (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot
     (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 10)) 2)) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 13))))) q50 0 (@Tropic.checked q8 q15 _ 31 rfl rfl) q37 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q52) q37 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q5 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 q10 31 rfl rfl) (Classical.byContradiction q52) q37
     (Tropic.Mag.twoMark q8 p) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q11 31 rfl rfl) q36 q53 _ (Tropic.Mag.plus _ _ _ _ q39 _ q54) q55 :);
     (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

end Ray

open Ray

/-- A calibrated system generated by axes. In particular seed
signs calibrate each other. -/
structure Bay (E : Lab C) (p : G.R) where
  seed : E.Ray → E.Ray → Prop
  symm {x y} : seed x y → seed y x
  mild {x y} : seed x y → x.Mild p
  splits {x x' y y'} : seed x x' → seed y y' → Splits p x y y'

namespace Bay
variable (F : Bay E p)

/-- Tester calibrated against the generators. -/
structure Cal (X : E.Ray) : Prop where
  mild : X.Mild p
  splits {y y'} : F.seed y y' → Splits p X y y'

/-- Paired ray: splits against every tester. -/
structure Beam (X X' : E.Ray) : Prop where
  fst : F.Cal X
  snd : F.Cal X'
  splits {z} : F.Cal z → Splits p z X X'

/-- Ray has an opposite in the system. -/
def Span (X : E.Ray) := ∃ Y, F.Beam X Y

theorem cal (h : F.seed X X') : F.Cal X := ⟨F.mild h,F.splits h⟩
theorem beam (h : F.seed X X') : F.Beam X X' :=
  ⟨F.cal h,F.cal (F.symm h),fun t => t.splits h⟩

variable {F}

theorem Beam.symm (h : F.Beam X X') : F.Beam X' X :=
  ⟨h.snd,h.fst,fun t => (h.splits t).symm⟩

theorem Beam.mild (h : F.Beam X X') : X.Mild p := h.fst.mild

theorem Beam.opp (h : F.Beam X X') : Opp p X X' :=
  opp_by_test h.mild h.symm.mild (h.splits h.fst) (h.splits h.snd)

theorem Beam.span (h : F.Beam X X') : F.Span X := ⟨_,h⟩
theorem Span.cal (h : F.Span X) : F.Cal X := h.choose_spec.fst
theorem Span.mild (h : F.Span X) : X.Mild p := h.cal.mild

theorem Cal.near (h : F.Cal X) (k : X ≈ᵣ[p] Y) : F.Cal Y := by
  refine ⟨h.mild.near k, ?_⟩
  intro x x' a
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := pair Y x + pair Y x'
   let q7 := q6 - 0
   let q8 := pair X x + pair X x' - 0
   let q9 := Tropic.Step.zero q4
   let q10 := Tropic.Step.one q4
   let q11 := pair X x' - pair Y x'
   let q12 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q10) fun h => q7)) (Tropic.fork q4 3 (fun h => pair Y x) (Tropic.fork q4 4 (fun h =>
                                      pair Y x') fun h => q6))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q9) (Tropic.fork q4 7 (fun h => pair X x - pair Y x) fun h => pair X x)) (Tropic.fork q4 9 (fun h => q11) (Tropic.fork q4 10
     (fun h => pair X x') fun h => pair X x + pair X x'))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 q6 23 rfl rfl) (Tropic.Op.subRow q4 q6 q9)
   have q14 := Tropic.spot_intro q4 q12 7 (pair X x - pair Y x) 23 rfl rfl
   have q15 := Tropic.Lin.radd q4 q12 (pair X x - pair Y x) (Tropic.Pack.spot (Nat.pow 23 7)) q14 (pair Y x) (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q12 3 (pair Y x) 23 rfl rfl) (pair X x) (Tropic.Pack.spot (Nat.pow 23 8))
     (Tropic.spot_intro q4 q12 8 (pair X x) 23 rfl rfl) (Tropic.Op.subRow q4 (pair X x) (pair Y x))
   have q16 := Tropic.Lin.rzNeg q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 5 q6 23 rfl rfl) rfl) _ q17
   have q19 := Tropic.spot_intro q4 q12 11 (pair X x + pair X x') 23 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) _ _ q19 (Tropic.Op.subRow q4 (pair X x + pair X x') q9)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (Tropic.spot_intro q4 q12 8 (pair X x) 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q12 11 _ 23 rfl rfl) rfl)) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q21
   have q23 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q22)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q8) (@Iff.refl _) (splits h a)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q11) (@Iff.refl _) (Near.pair_l k (Bay.mild _ (symm _ a)))
   have q36 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q46 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q48 := fun (q1 : ¬Splits p Y x x') => have q26 := (fun (q25 : ¬Tropic.Cmp q4 p q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26)
     (Tropic.Step.cmp_z _ _ _ _ q27) :); have q30 := (fun (q24 : Tropic.Cmp q4 q5 q7 (pair X x - pair Y x)) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Near.pair_l G κ C E X Y x p k (@Bay.mild G κ C E p F x x' a))) (Tropic.Step.cmp_link _ _ _ _ q24 q28) _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p p q10 _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) q7 _
     (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q7 _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _ q14 q24 q28
     (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q30) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) (Classical.byContradiction q26)
     (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q4 p) :); have q38 := (fun (q32 : Tropic.Cmp q4 q5 q7 q11) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) q32 q28 (Tropic.Mag.twoMark q4 p) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) q33
     (Tropic.Step.cmp_link _ _ _ _ q32 q28) _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall q4 q12 false q7 false q11 (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) q38 :); have q43 := (fun (q2 : ¬Tropic.Cmp q4 q5 q7 q8) => have q40 := (Tropic.Lin.ofSmall q4 q12 false q7 true q8 (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) q2 :); have q41 := (Tropic.Lin.plus q4 q12 false q7 (Tropic.Pack.spot (Nat.pow 23 9)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q40 :); (Tropic.Lin.finish q4 q12 false q7 true
     (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q31 _ q41) 0 (@Tropic.checked q4 q12 _ 23 rfl rfl) q28 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q28 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) (Classical.byContradiction q43) q28 (Tropic.Mag.twoMark q4 p) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) q27 q44 _ (Tropic.Mag.plus _ _ _ _ q34 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

theorem Beam.near (h : F.Beam X X') (a : X ≈ᵣ[p] Y) (b : X' ≈ᵣ[p] Y') : F.Beam Y Y' := by
  refine ⟨h.fst.near a, h.snd.near b, ?_⟩
  intro z k
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := pair z Y + pair z Y'
   let q7 := q6 - 0
   let q8 := pair z X + pair z X' - 0
   let q9 := Tropic.Step.zero q4
   let q10 := Tropic.Step.one q4
   let q11 := pair z X' - pair z Y'
   let q12 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q10) fun h => q7)) (Tropic.fork q4 3 (fun h => pair z Y) (Tropic.fork q4 4 (fun h =>
                                      pair z Y') fun h => q6))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q9) (Tropic.fork q4 7 (fun h => pair z X - pair z Y) fun h => pair z X)) (Tropic.fork q4 9 (fun h => q11) (Tropic.fork q4 10
     (fun h => pair z X') fun h => pair z X + pair z X'))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 q6 23 rfl rfl) (Tropic.Op.subRow q4 q6 q9)
   have q14 := Tropic.spot_intro q4 q12 7 (pair z X - pair z Y) 23 rfl rfl
   have q15 := Tropic.Lin.radd q4 q12 (pair z X - pair z Y) (Tropic.Pack.spot (Nat.pow 23 7)) q14 (pair z Y) (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q12 3 (pair z Y) 23 rfl rfl) (pair z X) (Tropic.Pack.spot (Nat.pow 23 8))
     (Tropic.spot_intro q4 q12 8 (pair z X) 23 rfl rfl) (Tropic.Op.subRow q4 (pair z X) (pair z Y))
   have q16 := Tropic.Lin.rzNeg q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 5 q6 23 rfl rfl) rfl) _ q17
   have q19 := Tropic.spot_intro q4 q12 11 (pair z X + pair z X') 23 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) _ _ q19 (Tropic.Op.subRow q4 (pair z X + pair z X') q9)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (Tropic.spot_intro q4 q12 8 (pair z X) 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q12 11 _ 23 rfl rfl) rfl)) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q21
   have q23 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q22)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q8) (@Iff.refl _) (splits h k)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q11) (@Iff.refl _) (Near.pair_r b (Cal.mild k))
   have q36 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q46 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q48 := fun (q1 : ¬Splits p z Y Y') => have q26 := (fun (q25 : ¬Tropic.Cmp q4 p q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26)
     (Tropic.Step.cmp_z _ _ _ _ q27) :); have q30 := (fun (q24 : Tropic.Cmp q4 q5 q7 (pair z X - pair z Y)) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Near.pair_r G κ C E X Y z p a (@Cal.mild G κ C E p F z k))) (Tropic.Step.cmp_link _ _ _ _ q24 q28) _ (@Tropic.Mag.plus q4 q12 p _ (@Tropic.Mag.weak q4 q12 p p q10 _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) q7 _
     (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) (@Tropic.Mag.rootMark q4 p)) _ (@Tropic.Mag.weak q4 q12 p q5 q7 _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _ q14 q24 q28
     (@Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q30) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) (Classical.byContradiction q26)
     (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q4 p) :); have q38 := (fun (q32 : Tropic.Cmp q4 q5 q7 q11) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) q32 q28 (Tropic.Mag.twoMark q4 p) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) q33
     (Tropic.Step.cmp_link _ _ _ _ q32 q28) _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall q4 q12 false q7 false q11 (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.spot_intro q4 q12 9 q11 23 rfl rfl) q38 :); have q43 := (fun (q2 : ¬Tropic.Cmp q4 q5 q7 q8) => have q40 := (Tropic.Lin.ofSmall q4 q12 false q7 true q8 (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) q2 :); have q41 := (Tropic.Lin.plus q4 q12 false q7 (Tropic.Pack.spot (Nat.pow 23 9)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q40 :); (Tropic.Lin.finish q4 q12 false q7 true
     (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q31 _ q41) 0 (@Tropic.checked q4 q12 _ 23 rfl rfl) q28 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q28 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 2 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) (Classical.byContradiction q43) q28 (Tropic.Mag.twoMark q4 p) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q12 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 23 rfl rfl) q27 q44 _ (Tropic.Mag.plus _ _ _ _ q34 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

theorem Span.near (h : F.Span X) (a : X ≈ᵣ[p] Y) : F.Span Y :=
  (h.choose_spec.near a (.refl _)).span

theorem Cal.ext (h : F.Cal X) (k : F.Cal Y)
    (e : ∀ Z, F.Cal Z → X.pair Z =ₐ[p] Y.pair Z) : X ≈ᵣ[p] Y := by
  rw [Near,d2_formula]
  unfold energy
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 2 * pair X Y
   let q4 := pair X X + pair Y Y - q3
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 := pair X Y - pair Y Y
   have q9 := @Iff.mp _ (¬Tropic.Cmp q6 p q7 q8) (@Iff.refl _) (e _ k)
   let q11 := Tropic.Step.two q6
   have q12 := Tropic.Op.scaleMul q6 2 (pair X Y) q3 1 2 rfl (Tropic.Op.castRow q6 2)
   let q13 := pair X X - pair Y X
   let q14 := Tropic.Op.sub q6 (pair X Y) (pair Y X)
   let q15 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => pair X X) fun h => pair Y Y)))
                                      (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => pair X X + pair Y Y) (Tropic.fork q6 6 (fun h => q3) fun h => pair X Y)) (Tropic.fork q6 8 (fun h => q13) (Tropic.fork q6 9 (fun h => pair Y X) fun h =>
     q14))) }
   have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q15 6 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7 (pair X Y) 23 rfl rfl) _ _ q12
   have q17 := Tropic.spot_intro q6 q15 5 (pair X X + pair Y Y) 23 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 2 q4 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6 q3 23 rfl rfl) _ _ q17 (Tropic.Op.subRow q6 (pair X X + pair Y Y) q3)
   have q19 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 23 rfl rfl) rfl) _ q19
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 8 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 9 (pair Y X) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 (pair X X) 23 rfl rfl) (Tropic.Op.subRow q6 (pair X X) (pair Y X))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q8 _ (@Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 4 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7
     (pair X Y) 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (@Tropic.spot_intro q6 q15 10 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 9 (pair Y X) 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 7 (pair X Y) 23 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q6 p q7 q13) (@Iff.refl _) (e _ h)
   have q31 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q35 := Tropic.Lin.ofZero _ _ false q4 _ q23
   have q38 := @Iff.mp _ (Tropic.Good q6 false false q14) (Tropic.Op.eqSub q6 (pair X Y) (pair Y X)) (@pair_comm G κ C E X Y)
   have q39 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q6 q15 10 q14 23 rfl rfl) q38
   have q45 := fun (q1 : ¬Much p q4 1) => have q27 := (fun (q26 : ¬Tropic.Cmp q6 p q7 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27)
     (Tropic.Step.cmp_z _ _ _ _ q9) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q4 23 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q9)
     (Tropic.Mag.rootMark q6 p) :); have q33 := (fun (q24 : Tropic.Cmp q6 q11 q4 q13) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q4 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 8 q13 23 rfl rfl) q24 q28
     (Tropic.Mag.twoMark q6 p) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 8 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q7 23 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q24 q28) _
     (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall q6 q15 false q4 true q13 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q15 8 q13 23 rfl rfl) q33 :);
     have q36 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q34 :); have q42 := (fun (q10 : ¬Tropic.Cmp q6 q11 q4 q8) => have q37 := (Tropic.Lin.ofSmall q6 q15 false q4 false q8 (Tropic.Pack.spot
     (Nat.pow 23 0)) (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) q10 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q37 (Tropic.Pack.spot (Nat.pow 23 10)) q39 :); (Tropic.Lin.finish q6 q15 false q4 true
     (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q6 _ 2 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
     (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 10))))
     (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) q28 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q28 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q9 q43 _ (@Tropic.Mag.plus q6 q15 p _ q29 _ (@Tropic.Mag.weak q6 q15 p q11 q4 _ (Tropic.spot_intro q6 q15 2 q4 23 rfl rfl) q8 _
     (Tropic.spot_intro q6 q15 0 q8 23 rfl rfl) (Classical.byContradiction q42) q28 (Tropic.Mag.twoMark q6 p))) (@Tropic.checked q6 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :)
   exact Classical.byContradiction q45)

theorem Cal.zero : F.Cal 0 :=
  ⟨.zero,fun {y y'} _ => by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Scale.instIsStrictOrderedRingR G
                             let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                             let q4 := pair 0 y + pair 0 y' - 0
                             have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair 0 y) fun h => pair 0 y') (Tropic.fork q3 2 (fun h => pair 0 y + pair 0 y') (Tropic.fork q3 3 (fun h => q4)
                               fun h => Tropic.Step.zero q3)) }) 0 (pair 0 y) 11 rfl rfl
                             have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair 0 y) fun h => pair 0 y') (Tropic.fork q3 2 (fun h => pair 0 y + pair 0 y') (Tropic.fork q3 3 (fun h => q4)
                               fun h => Tropic.Step.zero q3)) }) 1 (pair 0 y') 11 rfl rfl
                             have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair 0 y) fun h => pair 0 y') (Tropic.fork q3 2 (fun h => pair 0 y + pair 0 y') (Tropic.fork q3 3 (fun h => q4)
                               fun h => Tropic.Step.zero q3)) }) 2 (pair 0 y + pair 0 y') 11 rfl rfl
                             have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl (Scale.R G) (pair 0 y + pair 0 y'))
                             have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ _))
                             have q10 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                             have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair 0 y) fun h => pair 0 y') (Tropic.fork q3 2 (fun h => pair 0 y + pair 0 y') (Tropic.fork q3 3 (fun h => q4)
                               fun h => Tropic.Step.zero q3)) }) 4 (Tropic.Step.zero q3) 11 rfl rfl
                             have q12 := Tropic.Lin.ofGood _ _ false q4 false _ _ q11 (@Eq.refl (Scale.R G) (Tropic.Step.zero q3))
                             have q13 := Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.spot (Nat.pow 11 4)) q12
                             have q14 := Tropic.Lin.ofGood _ _ false q4 true _ _ q5 (@zero_pair G κ C E y)
                             have q15 := Tropic.Lin.ofGood _ _ false q4 true _ _ q6 (@zero_pair G κ C E y')
                             have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q15
                             let q18 := Tropic.Step.one q3
                             have q22 := fun (q20 : Tropic.Good q3 false false q18) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                             have q25 := fun (q1 : ¬Splits p 0 y y') => have q19 := (fun (q17 : ¬Tropic.Cmp q3 p q18 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                               (Classical.byContradiction q19) q22 :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair 0 y) fun h => pair 0 y') (Tropic.fork q3 2 (fun h => pair 0 y + pair 0 y')
                                                                          (Tropic.fork q3 3 (fun h => q4) fun h => Tropic.Step.zero q3)) }) false q4 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl)
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                          (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q23 :)
                             exact Classical.byContradiction q25)⟩

theorem Beam.zero : F.Beam 0 0 :=
  ⟨.zero,.zero,fun {z} _ => by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Scale.instIsStrictOrderedRingR G
                                let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                let q4 := pair z 0 + pair z 0 - 0
                                have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair z 0) fun h => pair z 0 + pair z 0) (Tropic.fork q3 2 (fun h => q4) fun h => Tropic.Step.zero q3) }) 0
                                  (pair z 0) 11 rfl rfl
                                have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair z 0) fun h => pair z 0 + pair z 0) (Tropic.fork q3 2 (fun h => q4) fun h => Tropic.Step.zero q3) }) 1
                                  (pair z 0 + pair z 0) 11 rfl rfl
                                have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q5 _ _ q6 (@Eq.refl (Scale.R G) (pair z 0 + pair z 0))
                                have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 2 q4 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (@Tropic.Op.subRow q3 _ _))
                                have q9 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q7 _ q8)
                                have q10 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair z 0) fun h => pair z 0 + pair z 0) (Tropic.fork q3 2 (fun h => q4) fun h => Tropic.Step.zero q3) }) 3
                                  (Tropic.Step.zero q3) 11 rfl rfl
                                have q11 := Tropic.Lin.ofGood _ _ false q4 false _ _ q10 (@Eq.refl (Scale.R G) (Tropic.Step.zero q3))
                                have q12 := Tropic.Lin.ofGood _ _ false q4 true _ _ q5 (@pair_zero G κ C E z)
                                have q13 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q12 2
                                have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q11 _ q13
                                let q16 := Tropic.Step.one q3
                                have q20 := fun (q18 : Tropic.Good q3 false false q16) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q18)
                                have q23 := fun (q1 : ¬Splits p z 0 0) => have q17 := (fun (q15 : ¬Tropic.Cmp q3 p q16 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q21 := (Tropic.Step.cmp_link _ _ _ _
                                  (Classical.byContradiction q17) q20 :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => pair z 0) fun h => pair z 0 + pair z 0) (Tropic.fork q3 2 (fun h => q4)
                                                                             fun h => Tropic.Step.zero q3) }) false q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 11 1)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2)))
                                                                             (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q21 :)
                                exact Classical.byContradiction q23)⟩

theorem Span.zero : F.Span 0 := Beam.zero.span

theorem Cal.add (h : F.Cal X) (k : F.Cal Y) : F.Cal (X + Y) :=
  ⟨h.mild.add k.mild,fun a =>
    Splits.add (F.beam a).opp h.mild k.mild (h.splits a) (k.splits a)⟩

theorem Span.add_pair (hx : F.Span X) (hy : F.Cal Y) (hz : F.Cal Z) :
    (Y + X).pair Z =ₐ[p] Y.pair Z + X.pair Z := by
  obtain ⟨_,h⟩ := hx
  exact h.opp.add_pair hy.mild hz.mild (h.splits hy) (h.splits hz)

theorem Beam.add (h : F.Beam X X') (k : F.Beam Y Y') :
    F.Beam (X + Y) (X' + Y') := by
  refine ⟨h.fst.add k.fst, h.snd.add k.snd, ?_⟩
  intro z g
  unfold Splits
  rw [z.pair_comm,z.pair_comm]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := pair (X + Y) z + pair (X' + Y') z
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := q2 - 0
   let q8 := pair Y z + pair Y' z
   let q9 := q8 - 0
   let q10 := Tropic.Step.one q5
   let q11 := Tropic.Step.zero q5
   let q12 := pair (X + Y) z - (pair X z + pair Y z)
   let q13 := pair (X' + Y') z - (pair X' z + pair Y' z)
   let q14 := pair X z + pair X' z - 0
   let q15 : (Tropic.Basis q5) := { base := 37, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q10) (Tropic.fork q5 2 (fun h => q7) fun h => pair (X + Y) z)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => pair (X' + Y') z) fun h => q2) (Tropic.fork q5 6 (fun h => q11) (Tropic.fork q5 7 (fun h => pair X z) fun h => pair Y z)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => pair X z + pair Y z) fun h => q12) (Tropic.fork q5 11 (fun h => pair X' z) fun h => pair Y' z)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => pair X' z + pair Y' z) fun h => q13) (Tropic.fork q5 15
     (fun h => pair X z + pair X' z) (Tropic.fork q5 16 (fun h => q14) fun h => q8)))) }
   have q16 := Tropic.spot_intro q5 q15 3 (pair (X + Y) z) 37 rfl rfl
   have q17 := Tropic.spot_intro q5 q15 4 (pair (X' + Y') z) 37 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ (Tropic.spot_intro q5 q15 5 q2 37 rfl rfl) (@Eq.refl (Scale.R G) q2)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 2 q7 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 q11 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q2 37 rfl rfl) (Tropic.Op.subRow q5 q2 q11)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (@Tropic.spot_intro q5 q15 10 q12 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 9 _ 37 rfl rfl) _ _ q16 (@Tropic.Op.subRow q5 _ _))) _
     (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 13 _ 37 rfl rfl) rfl))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 8 _ 37 rfl rfl) _ _
     (@Tropic.spot_intro q5 q15 9 _ 37 rfl rfl) rfl)) _ q21
   have q23 := Tropic.spot_intro q5 q15 11 (pair X' z) 37 rfl rfl
   have q24 := Tropic.spot_intro q5 q15 15 (pair X z + pair X' z) 37 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 7 (pair X z) 37 rfl rfl) _ _ q23 _ _ q24 rfl
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _ (@Tropic.spot_intro q5 q15 14 q13 37 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 13 _ 37 rfl rfl) _ _ q17 (@Tropic.Op.subRow q5 _ _))) _ q25
   have q27 := Tropic.spot_intro q5 q15 12 (pair Y' z) 37 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 8 (pair Y z) 37 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q5 q15 17 q8 37 rfl rfl) (@Eq.refl (Scale.R G) q8)
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 0 q9 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 q11 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 17 q8 37 rfl rfl) (Tropic.Op.subRow q5 q8 q11)
   have q30 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q29)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 16 q14 37 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 6 q11 37 rfl rfl) _ _ q24 (@Tropic.Op.subRow q5 _ q11))) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q31)
   have q33 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q15 6 q11 37 rfl rfl) (@Eq.refl (Scale.R G) q11)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q5 p q10 q9) (@Iff.refl _) (Splits.eq (splits k g))
   have q39 := @Iff.mp _ (¬Tropic.Cmp q5 p q10 q12) (@Iff.refl _) (Span.add_pair (span k) (fst h) g)
   have q42 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) 37 rfl rfl
   have q47 := Tropic.Lin.ofZero _ _ false q7 _ q32
   have q49 := @Iff.mp _ (¬Tropic.Cmp q5 p q10 q13) (@Iff.refl _) (Span.add_pair (span (symm k)) (snd h) g)
   have q65 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) 37 rfl rfl
   have q67 := fun (q1 : ¬AlmostEq p q2 0) => have q36 := (fun (q35 : ¬Tropic.Cmp q5 p q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36)
     (Tropic.Step.cmp_z _ _ _ _ q37) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q10 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q7 37 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q37)
     (Tropic.Mag.rootMark q5 p) :); have q44 := (fun (q34 : Tropic.Cmp q5 q6 q7 q12) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q7 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 q12 37 rfl rfl) q34 q38
     (Tropic.Mag.twoMark q5 p) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 10 q12 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 37 rfl rfl) q39 (Tropic.Step.cmp_link _ _ _ _ q34 q38) _
     (Tropic.Mag.plus _ _ _ _ q40 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofSmall q5 q15 false q7 false q12 (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.spot_intro q5 q15 10 q12 37 rfl rfl) q44 :);
     have q46 := (Tropic.Lin.plus q5 q15 false q7 (Tropic.Pack.spot (Nat.pow 37 6)) q33 (Tropic.Pack.spot (Nat.pow 37 10)) q45 :); have q51 := (fun (q48 : Tropic.Cmp q5 q6 q7 q13) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 14 q13 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 37 rfl rfl) q49 (Tropic.Step.cmp_link _ _ _ _ q48 q38) _ (@Tropic.Mag.plus q5 q15 p _ q40 _ (@Tropic.Mag.weak q5 q15 p q6 q7 _
     (Tropic.spot_intro q5 q15 2 q7 37 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 14 q13 37 rfl rfl) q48 q38 (Tropic.Mag.twoMark q5 p))) (@Tropic.checked q5 q15 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :);
     have q52 := (Tropic.Lin.ofSmall q5 q15 false q7 false q13 (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.spot_intro q5 q15 14 q13 37 rfl rfl) q51 :); have q55 := (fun (q53 : Tropic.Cmp q5 q6 q7 q14) =>
     have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 16 q14 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Splits.eq G κ C E p X X' z (@splits G κ C E p F X X' h z g)))
     (Tropic.Step.cmp_link _ _ _ _ q53 q38) _ (@Tropic.Mag.plus q5 q15 p _ q40 _ (@Tropic.Mag.weak q5 q15 p q6 q7 _ (Tropic.spot_intro q5 q15 2 q7 37 rfl rfl) q14 _ (Tropic.spot_intro q5 q15 16 q14 37 rfl rfl) q53 q38
     (Tropic.Mag.twoMark q5 p))) (@Tropic.checked q5 q15 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall q5 q15 false q7 false q14 (Tropic.Pack.spot (Nat.pow 37 16))
     (Tropic.spot_intro q5 q15 16 q14 37 rfl rfl) q55 :); have q62 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 q9) => have q57 := (Tropic.Lin.ofSmall q5 q15 false q7 false q9 (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.spot_intro q5 q15 0 q9 37 rfl rfl) q3 :); have q58 := (Tropic.Lin.plus q5 q15 false q7 (Tropic.Pack.spot (Nat.pow 37 16)) q56 (Tropic.Pack.spot (Nat.pow 37 0)) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 37 14)) q52 _ q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q47 _ q46) _ q59 :); (Tropic.Lin.finish q5 q15 false q7 false (Tropic.Pack.spot (Nat.pow 37 2)) (@Tropic.spot_intro q5 _ 2 q7 37 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot
     (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot
     (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 14)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 0))))) q60 0 (@Tropic.checked q5 q15 _ 37 rfl rfl) q38 :) :); have q63 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q62) q38 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q7 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q9 37 rfl rfl) (Classical.byContradiction q62) q38
     (Tropic.Mag.twoMark q5 p) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q9 37 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q10 37 rfl rfl) q37 q63 _ (Tropic.Mag.plus _ _ _ _ q40 _ q64) q65 :);
     (Tropic.Mag.finish _ _ q66 :)
   exact Classical.byContradiction q67)

theorem Span.add (h : F.Span X) (k : F.Span Y) : F.Span (X + Y) :=
  (h.choose_spec.add k.choose_spec).span

/-- In the system, unique opposite through p. -/
theorem Beam.dual (h : F.Beam X X') (k : F.Beam Y Y') (e : X ≈ᵣ[p] Y) :
    X' ≈ᵣ[p] Y' :=
  h.snd.ext k.snd fun _ g => by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
     let q5 := Tropic.Step.two q4
     let q6 := pair X' qi1 - pair Y' qi1
     let q7 := pair X qi1 - pair Y qi1
     let q8 := Tropic.Step.one q4
     let q9 := pair X qi1 + pair X' qi1
     let q10 := q9 - 0
     let q11 := pair Y qi1 + pair Y' qi1 - 0
     let q12 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q8) fun h => q6)) (Tropic.fork q4 3 (fun h => pair Y' qi1) (Tropic.fork q4 4 (fun h =>
                                        pair X' qi1) fun h => pair X qi1))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q9) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 9 (fun h => pair Y qi1)
       (Tropic.fork q4 10 (fun h => pair Y qi1 + pair Y' qi1) fun h => q11))) }
     have q13 := Tropic.spot_intro q4 q12 5 (pair X qi1) 23 rfl rfl
     have q14 := Tropic.spot_intro q4 q12 4 (pair X' qi1) 23 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) (@Eq.refl (Scale.R G) q9)
     have q16 := Tropic.spot_intro q4 q12 8 (Tropic.Step.zero q4) 23 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q4 q12 6 q9 23 rfl rfl) (Tropic.Op.subRow q4 q9 (Tropic.Step.zero q4))
     have q18 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q17)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 3 _ 23 rfl rfl) _ _
       (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 11 q11 23 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q4 q12 10 _ 23 rfl rfl)
       (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q12 q7 _ (@Tropic.spot_intro q4 q12 0 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 23 rfl rfl) _ _ q13 (@Tropic.Op.subRow q4 _ _)))
     have q21 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
     have q25 := @Iff.mp _ (¬Tropic.Cmp q4 p q8 q7) (@Iff.refl _) (Near.pair_l e (Cal.mild g))
     have q27 := @Iff.mp _ (¬Tropic.Cmp q4 p q8 q10) (@Iff.refl _) (Splits.eq (splits h g))
     have q30 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q45 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
     have q47 := fun (q1 : ¬AlmostEq p (pair X' qi1) (pair Y' qi1)) => have q24 := (fun (q23 : ¬Tropic.Cmp q4 p q8 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
       (Tropic.Step.cmp_z _ _ _ _ q25) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q6 23 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25)
       (Tropic.Mag.rootMark q4 p) :); have q32 := (fun (q22 : Tropic.Cmp q4 q5 q6 q10) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) q22 q26
       (Tropic.Mag.twoMark q4 p) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q8 23 rfl rfl) q27 (Tropic.Step.cmp_link _ _ _ _ q22 q26) _
       (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofSmall q4 q12 false q6 false q10 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q4 q12 7 q10 23 rfl rfl) q32 :);
       have q34 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 23 7)) q33 :); have q37 := (fun (q35 : Tropic.Cmp q4 q5 q6 q11) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 11 q11 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q12 1 q8 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Splits.eq G κ C E p Y Y' qi1 (@splits G κ C E p F Y Y' k qi1 g))) (Tropic.Step.cmp_link _ _ _ _ q35 q26) _ (@Tropic.Mag.plus q4 q12 p _ q28 _
       (@Tropic.Mag.weak q4 q12 p q5 q6 _ (Tropic.spot_intro q4 q12 2 q6 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 11 q11 23 rfl rfl) q35 q26 (Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q12 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.ofSmall q4 q12 false q6 true q11 (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q4 q12 11 q11 23 rfl rfl) q37 :); have q42 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 q7) =>
       have q39 := (Tropic.Lin.ofSmall q4 q12 false q6 true q7 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q4 q12 0 q7 23 rfl rfl) q2 :); have q40 := (Tropic.Lin.plus q4 q12 false q6 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 11))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q39 :); (Tropic.Lin.finish q4 q12 false q6 false (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q6 23 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
       (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q40) 0 (@Tropic.checked q4 q12 _ 23 rfl rfl) q26 :) :);
       have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q26 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q7 23 rfl rfl)
       (Classical.byContradiction q42) q26 (Tropic.Mag.twoMark q4 p) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q8 23 rfl rfl) q25 q43 _
       (Tropic.Mag.plus _ _ _ _ q28 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
     exact Classical.byContradiction q47)

variable {a : ℝˢ} (m : G.Mod a) (b : G.res a ≼ₐ[p] 1)
include b

theorem Cal.scale (h : F.Cal X) : F.Cal (X.scale a m) := by
  refine ⟨h.mild.scale a m b, ?_⟩
  intro y y' k
  rw [Splits,scale_pair,scale_pair,← mul_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := max (Scale.res G a) 0
   let q3 := pair X y + pair X y'
   let q4 := q2 * q3
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Tropic.Step.zero q7
   let q10 := q4 - 0
   let q11 := Tropic.Op.sub q7 q2 q9
   let q12 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q3 - 0) fun h => Tropic.Step.one q7) (Tropic.fork q7 2 (fun h => q2) (Tropic.fork q7 3 (fun h => q3) fun h => q4)))
                                      (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q10) fun h => Scale.res G a) (Tropic.fork q7 7 (fun h => q11) (Tropic.fork q7 8 (fun h => q9) fun h => Tropic.Op.sub q7 q2 (Scale.res G a)))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 (q3 - 0) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q3 19 rfl rfl) (Tropic.Op.subRow q7 q3 q9)
   have q14 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) rfl
   have q20 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q4 _
     (@Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) (@Tropic.Op.subRow q7 q4 q9)))
   have q21 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) rfl
   have q34 := Tropic.spot_intro q7 q12 1 (Tropic.Step.one q7) 19 rfl rfl
   have q35 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q34)
   have q38 := Tropic.Mag.ofUnit _ _ p _ q35
   have q41 := Tropic.spot_intro q7 q12 6 (Scale.res G a) 19 rfl rfl
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 9 _ 19 rfl rfl) _ _ q41 q2 _ (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 _)) _ (@Tropic.Lin.rzNeg q7 q12 _
     (@Tropic.Lin.radd q7 q12 q11 _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q9)))
   have q44 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q9)
   have q45 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q44
   have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q43) (Tropic.Pack.spot (Nat.pow 19 8)) q45
   have q49 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q11 _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q2 _
     (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q9)))
   have q50 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) rfl
   have q74 := @Iff.mp _ (¬Tropic.Cmp q7 p (Tropic.Step.one q7) (q3 - 0)) (@Iff.refl _) (splits h k)
   have q75 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))))) 19 rfl rfl
   have q77 := fun (q1 : ¬AlmostEq p q4 0) => have q25 := (fun (q24 : ¬Tropic.Cmp q7 p (Tropic.Step.one q7) q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25)
     (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _) (@splits G κ C E p F X h y y' k))) :); have q28 := (fun (q19 : ¬Tropic.Cmp q7 q8 q10 q4) => have q22 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) q19 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q22 :); (Tropic.Lin.finish q7 q12 false q10 true
     (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
     (@Tropic.checked q7 q12 _ 19 rfl rfl) q26 :) :); have q30 := (fun (q18 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 (Tropic.Step.prod_right q7 q2 q3 q4 rfl q18) :);
     have q32 := (fun (q5 : ¬Tropic.Cmp q7 q8 q3 (q3 - 0)) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 0 (q3 - 0) 19 rfl rfl) q5 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 19 8)) q15 (Tropic.Pack.spot (Nat.pow 19 0)) q16 :); (Tropic.Lin.finish q7 q12 false q3 false (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q7 _ 3 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 0))))
     (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0 (@Tropic.checked q7 q12 _ 19 rfl rfl) q30 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q30 :); have q36 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) q26 :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) rfl q36 :);
     have q39 := (Tropic.Mag.ofUnit _ _ p _ q37 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) (Classical.byContradiction q25) (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _)
     (@splits G κ C E p F X h y y' k))) (Tropic.Mag.rootMark q7 p) :); have q55 := (fun (q53 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26
     (Tropic.Step.prod_left q7 q2 q3 q4 rfl q53) :); have q57 := (fun (q48 : ¬Tropic.Cmp q7 q8 q2 q11) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) q48 :);
     have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q50 (Tropic.Pack.spot (Nat.pow 19 7)) q51 :); (Tropic.Lin.finish q7 q12 false q2 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 0 (@Tropic.checked q7 q12 _ 19 rfl rfl) q55 :) :); have q59 := (fun (q47 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q2 (Scale.res G a))) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 (Tropic.Op.maxComp q7 (Scale.res G a) q9 q47) :); have q60 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q59) :);
     have q61 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q7 q12 9 _ 19 rfl rfl) q60 :); have q66 := (fun (q63 : Tropic.Good q7 true true q11) => have q64 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7
     (Scale.res G a) q9) q63 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 q64 :) :); have q68 := (fun (q42 : ¬Tropic.Promo q7 true q11 (Scale.res G a)) => have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q61 :); (Tropic.Lin.finish q7 q12 true q11 true (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q62) 0 (@Tropic.checked q7 q12 _ 19 rfl rfl) q66 :) :);
     have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ q34 b
     (Tropic.Step.cmp_link _ q8 _ _ q69 q70) (Tropic.Mag.rootMark q7 p) :); have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) _ (Tropic.Mag.plus _ _ _ _ q40 _ q71) :); have q73 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 q12 p _ (@Tropic.Mag.weak q7 q12 p q8 q10 _ (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) (Classical.byContradiction q28) q26 (@Tropic.Mag.twoMark q7 p)) _
     (@Tropic.Mag.weak q7 q12 p q8 q3 _ (Tropic.spot_intro q7 q12 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 (q3 - 0) 19 rfl rfl) (Classical.byContradiction q32) q30 (@Tropic.Mag.twoMark q7 p))) _ (@Tropic.Mag.plus q7 q12 p _
     (@Tropic.Mag.weak q7 q12 p q8 q2 _ (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) (Classical.byContradiction q57) q55 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q12 p q8 q11 _
     (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) _ _ q41 q69 q70 (@Tropic.Mag.twoMark q7 p))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 (q3 - 0) 19 rfl rfl) _ _ q34 q74 q33 _
     (Tropic.Mag.plus _ _ _ _ q72 _ q73) q75 :); (Tropic.Mag.finish _ _ q76 :)
   exact Classical.byContradiction q77)

theorem Beam.scale (h : F.Beam X X') : F.Beam (X.scale a m) (X'.scale a m) := by
  refine ⟨h.fst.scale m b, h.snd.scale m b, ?_⟩
  intro z k
  rw [Splits,z.pair_comm,z.pair_comm,scale_pair,scale_pair,← mul_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := max (Scale.res G a) 0
   let q3 := pair X z + pair X' z
   let q4 := q2 * q3
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Tropic.Step.zero q7
   let q10 := q4 - 0
   let q11 := Tropic.Op.sub q7 q2 q9
   let q12 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q3 - 0) fun h => Tropic.Step.one q7) (Tropic.fork q7 2 (fun h => q2) (Tropic.fork q7 3 (fun h => q3) fun h => q4)))
                                      (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q10) fun h => Scale.res G a) (Tropic.fork q7 7 (fun h => q11) (Tropic.fork q7 8 (fun h => q9) fun h => Tropic.Op.sub q7 q2 (Scale.res G a)))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 (q3 - 0) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q3 19 rfl rfl) (Tropic.Op.subRow q7 q3 q9)
   have q14 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) rfl
   have q20 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q4 _
     (@Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) (@Tropic.Op.subRow q7 q4 q9)))
   have q21 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q7 p (Tropic.Step.one q7) (q3 - 0)) (@Iff.refl _) (Splits.eq (splits h k))
   have q35 := Tropic.spot_intro q7 q12 1 (Tropic.Step.one q7) 19 rfl rfl
   have q36 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q35)
   have q39 := Tropic.Mag.ofUnit _ _ p _ q36
   have q42 := Tropic.spot_intro q7 q12 6 (Scale.res G a) 19 rfl rfl
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 9 _ 19 rfl rfl) _ _ q42 q2 _ (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 _)) _ (@Tropic.Lin.rzNeg q7 q12 _
     (@Tropic.Lin.radd q7 q12 q11 _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q9)))
   have q45 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q9)
   have q46 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q45
   have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q44) (Tropic.Pack.spot (Nat.pow 19 8)) q46
   have q50 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q11 _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) q2 _
     (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q9)))
   have q51 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q7 q12 8 q9 19 rfl rfl) rfl
   have q75 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))))) 19 rfl rfl
   have q77 := fun (q1 : ¬AlmostEq p q4 0) => have q25 := (fun (q24 : ¬Tropic.Cmp q7 p (Tropic.Step.one q7) q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25)
     (Tropic.Step.cmp_z _ _ _ _ q26) :); have q29 := (fun (q19 : ¬Tropic.Cmp q7 q8 q10 q4) => have q22 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) q19 :); have q23 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 19 8)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q22 :); (Tropic.Lin.finish q7 q12 false q10 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q7 q12 _ 19 rfl rfl) q27 :) :); have q31 := (fun (q18 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q29) q27 (Tropic.Step.prod_right q7 q2 q3 q4 rfl q18) :); have q33 := (fun (q5 : ¬Tropic.Cmp q7 q8 q3 (q3 - 0)) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 0
     (q3 - 0) 19 rfl rfl) q5 :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q15 (Tropic.Pack.spot (Nat.pow 19 0)) q16 :); (Tropic.Lin.finish q7 q12 false q3 false (Tropic.Pack.spot (Nat.pow 19 3))
     (@Tropic.spot_intro q7 _ 3 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0 (@Tropic.checked q7 q12 _ 19 rfl rfl) q31 :) :);
     have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q27 :); have q38 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) rfl q37 :); have q40 := (Tropic.Mag.ofUnit _ _ p _ q38 :);
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q7 p) :); have q56 := (fun
     (q54 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q27 (Tropic.Step.prod_left q7 q2 q3 q4 rfl q54) :); have q58 := (fun (q49 : ¬Tropic.Cmp q7 q8 q2 q11) =>
     have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) q49 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q51 (Tropic.Pack.spot (Nat.pow 19 7)) q52 :);
     (Tropic.Lin.finish q7 q12 false q2 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q53) 0
     (@Tropic.checked q7 q12 _ 19 rfl rfl) q56 :) :); have q60 := (fun (q48 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q2 (Scale.res G a))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q56 (Tropic.Op.maxComp q7
     (Scale.res G a) q9 q48) :); have q61 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q60) :); have q62 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q7 q12 9 _ 19 rfl rfl) q61 :); have q67 := (fun
     (q64 : Tropic.Good q7 true true q11) => have q65 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7 (Scale.res G a) q9) q64 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q56 q65 :) :); have q69 := (fun
     (q43 : ¬Tropic.Promo q7 true q11 (Scale.res G a)) => have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q43) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 9))) q62 :); (Tropic.Lin.finish q7 q12 true q11 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))
     (Tropic.Lin.plus _ _ _ _ _ q47 _ q63) 0 (@Tropic.checked q7 q12 _ 19 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q71 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q58) q56 :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ q35 b (Tropic.Step.cmp_link _ q8 _ _ q70 q71) (Tropic.Mag.rootMark q7 p) :); have q73 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q39 _ q40) _ (Tropic.Mag.plus _ _ _ _ q41 _ q72) :); have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q12 p _ (@Tropic.Mag.weak q7 q12 p q8 q10 _ (Tropic.spot_intro q7 q12 5 q10 19 rfl rfl) q4 _
     (Tropic.spot_intro q7 q12 4 q4 19 rfl rfl) (Classical.byContradiction q29) q27 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q12 p q8 q3 _ (Tropic.spot_intro q7 q12 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0
     (q3 - 0) 19 rfl rfl) (Classical.byContradiction q33) q31 (@Tropic.Mag.twoMark q7 p))) _ (@Tropic.Mag.plus q7 q12 p _ (@Tropic.Mag.weak q7 q12 p q8 q2 _ (Tropic.spot_intro q7 q12 2 q2 19 rfl rfl) q11 _
     (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) (Classical.byContradiction q58) q56 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q12 p q8 q11 _ (Tropic.spot_intro q7 q12 7 q11 19 rfl rfl) _ _ q42 q70 q71
     (@Tropic.Mag.twoMark q7 p))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 (q3 - 0) 19 rfl rfl) _ _ q35 q26 q34 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) q75 :); (Tropic.Mag.finish _ _ q76 :)
   exact Classical.byContradiction q77)

theorem Span.scale (h : F.Span X) : F.Span (X.scale a m) :=
  (h.choose_spec.scale m b).span

end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
