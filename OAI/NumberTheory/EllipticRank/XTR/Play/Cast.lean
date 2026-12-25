-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Run

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain
namespace Deck
variable {D : Lab C} {d : Deck E} {e : Deck D}

theorem Gain_pair (g : Gain) (X Y : E.Ray) :
    (g.on X).pair (g.on Y) = g.cash G ^ 2 * X.pair Y := by
  rw [Gain.pair, X.pair_comm,Gain.pair,Y.pair_comm]
  ring

omit [Deep G] in
private theorem mixed {p : G.R} {F : Bay E p} {X Y Z}
    (x : F.Cal X) (y : F.Cal Y) (z : F.Span Z) :
    X.d2 (Y+Z) =ₐ[p]
      X.energy + (Y.energy + Z.energy + 2*Y.pair Z) - 2*(Y.pair X + Z.pair X) := by
  rw [Ray.d2_formula,Ray.energy_add,X.pair_comm]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Ray.energy X + (Ray.energy Y + Ray.energy Z + 2 * Ray.pair Y Z)
   let q4 := q3 - 2 * Ray.pair (Y + Z) X
   let q5 := Ray.pair Y X + Ray.pair Z X
   let q6 := 2 * q5
   let q7 := q3 - q6
   have q9 := @Scale.instIsStrictOrderedRingR G
   let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
   let q11 := q4 - q7
   let q12 := Ray.pair (Y + Z) X - q5
   have q13 := Tropic.Op.scaleMul q10 2 q5 q6 1 2 rfl (Tropic.Op.castRow q10 2)
   let q14 := Tropic.Step.one q10
   let q15 : (Tropic.Basis q10) := { base := 25, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q14) (Tropic.fork q10 2 (fun h => q11) (Tropic.fork q10 3 (fun h => 2 * Ray.pair (Y + Z) X) fun h =>
                                       Ray.pair (Y + Z) X))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => q4) fun h => q3) (Tropic.fork q10 7 (fun h => q6) (Tropic.fork q10 8 (fun h => q5) fun h => q7))) }
   have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q15 7 q6 25 rfl rfl) _ _ (Tropic.spot_intro q10 q15 8 q5 25 rfl rfl) _ _ q13
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ q4 _ (@Tropic.spot_intro q10 _ 5 q4 25 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 25 rfl rfl) q3 _ (@Tropic.spot_intro q10 _ 6 q3 25 rfl rfl)
     (@Tropic.Op.subRow q10 q3 _))) _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q10 _ _ _ (@Tropic.spot_intro q10 _ 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 4 _ 25 rfl rfl) 1 2 (@Tropic.Op.scaleMul q10 _ _ _ 1 2 rfl (@Tropic.Op.castRow q10 2))) _ q17
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q15 9 q7 25 rfl rfl) _ _ (Tropic.spot_intro q10 q15 7 q6 25 rfl rfl) _ _ (Tropic.spot_intro q10 q15 6 q3 25 rfl rfl) (Tropic.Op.subRow q10 q3 q6)
   have q20 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 q12 _ (@Tropic.spot_intro q10 q15 0 q12 25 rfl rfl) q5 _ (Tropic.spot_intro q10 q15 8 q5 25 rfl rfl) _ _
     (@Tropic.spot_intro q10 q15 4 _ 25 rfl rfl) (@Tropic.Op.subRow q10 _ q5))) 2
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 q11 _ (@Tropic.spot_intro q10 q15 2 q11 25 rfl rfl) q7 _ (Tropic.spot_intro q10 q15 9 q7 25 rfl rfl) q4 _
     (@Tropic.spot_intro q10 q15 5 q4 25 rfl rfl) (@Tropic.Op.subRow q10 q4 q7))) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q25 := Tropic.Lin.ofZero _ _ false q11 _ q22
   have q28 := @Iff.mp _ (¬Tropic.Cmp q10 p q14 q12) (@Iff.refl _) (Bay.Span.add_pair z y x)
   have q35 := Tropic.checked q10 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) 25 rfl rfl
   have q37 := fun (q1 : ¬AlmostEq p q4 q7) => have q27 := (fun (q26 : ¬Tropic.Cmp q10 p q14 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27)
     (Tropic.Step.cmp_z _ _ _ _ q28) :); have q31 := (fun (q8 : ¬Tropic.Cmp q10 (Tropic.Step.two q10) q11 q12) => have q23 := (Tropic.Lin.ofSmall q10 q15 false q11 false q12 (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.spot_intro q10 q15 0 q12 25 rfl rfl) q8 :); have q24 := (Tropic.Lin.times q10 q15 false q11 (Tropic.Pack.spot (Nat.pow 25 0)) q23 2 :); (Tropic.Lin.finish q10 q15 false q11 true (Tropic.Pack.spot (Nat.pow 25 2))
     (@Tropic.spot_intro q10 _ 2 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 25 4)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 8)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot
     (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 4))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 2)) (Tropic.Lin.plus _ _ _ _ _ q25 _ q24) 0 (@Tropic.checked q10 q15 _ 25 rfl rfl) q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q31) q29 :); have q33 := (Tropic.Mag.weak q10 q15 p p q14 (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q10 q15 1 q14 25 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q10 q15 2 q11 25 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q10 p) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q15 2 q11 25 rfl rfl) _ _
     (Tropic.spot_intro q10 q15 0 q12 25 rfl rfl) (Classical.byContradiction q31) q29 (Tropic.Mag.twoMark q10 p) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q15 0 q12 25 rfl rfl) _ _
     (Tropic.spot_intro q10 q15 1 q14 25 rfl rfl) q28 q32 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
   exact Classical.byContradiction q37)

set_option maxHeartbeats 4000000 in
theorem First.cast (h : d.First) (g : Glass E D (peak G))
    (w : d.Wed g.cable e) (cost : d.Expense e 1) : e.First := by
  have pair (r t) : (e.Y r plus).pair (e.Y t plus) =ₐ[peak G]
      (d.Y r plus).pair (d.Y t plus) := by
    unfold Y base
    rw [Gain_pair,Gain_pair]
    have p (s t) := g.pair (w (ipair (readName s) plus)) (w (ipair (readName t) plus))
    have : cool.cash G ^ 2 ≼ₐ[peak G] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               let q2 := cool.val
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := Tropic.Step.one q5
                                               have q7 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                               let q8 := Q 507000000
                                               have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                                               have q10 := Tropic.Step.cmp_link q5 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                               let q11 := Scale.R.val (Scale.res G q2)
                                               let q12 := q2 - q11
                                               let q13 := K⁻¹
                                               let q14 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => Scale.R.val
                                                                                  (cash cool G) ^ 2)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => q8) (Tropic.fork q5 6 (fun h => q13) fun h => Tropic.Op.sub q5 q2 q13)) }
                                               have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 25 rfl rfl)
                                               have q16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q15) 2
                                               have q21 := fun (q17 : Tropic.Good q5 false false q8) => have q18 := (Iff.mpr (Tropic.Step.inv_good q5 q8 q13 rfl false false) q17 :); have q19 := (Iff.mp
                                                 (Tropic.Step.inv_good q5 q8 q13 rfl true true) (Tropic.Step.of_zero q5 q13 true q18) :);
                                                 (@Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) q19 :)
                                               have q22 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q14 5 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) rfl q21
                                               have q23 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q22)
                                               have q24 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q14 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@Q_large _))) q10
                                               let q26 := Tropic.Step.two q5
                                               have q28 := Tropic.spot_intro q5 q14 7 (Tropic.Op.sub q5 q2 q13) 25 rfl rfl
                                               have q29 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q13) cool_val)
                                               have q34 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ q28 q13 _ (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) q2 _
                                                 (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 q13)))
                                               have q36 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q13) cool_val)
                                               have q40 := fun (q38 : Tropic.Good q5 true true q13) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                 (Tropic.Step.inv_good q5 q8 q13 rfl true true) q38)
                                               have q42 := fun (q33 : ¬Tropic.Cmp q5 q26 q13 q2) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) q33 :); have q37 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q35 (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q28 q36) :);
                                                 (Tropic.Lin.finish q5 q14 true q13 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 0 (@Tropic.checked q5 q14 _ 25 rfl rfl) q40 :)
                                               have q45 := fun (q43 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                 (Tropic.Step.inv_good q5 q8 q13 rfl true true) (@Tropic.Step.of_zero q5 q13 _ q43))
                                               have q46 := _root_.OAI.NumberTheory.RankCircuits.XTR.Player.Gain.cost cool
                                               have q48 := fun (q32 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q45 (Tropic.Step.sign_zero q5 q2 (And.left q46) q32)
                                               have q50 := fun (q25 : ¬Tropic.Cmp q5 q26 q2 q13) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 q29) :);
                                                 have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q2 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 7 _ 25 rfl rfl) q13 _
                                                 (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 q13))) _ q30 :);
                                                 (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) q31 0 (@Tropic.checked q5 q14 _ 25 rfl rfl) q48 :)
                                               have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q45
                                               have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) (Classical.byContradiction q50) q51 (Tropic.Mag.twoMark q5
                                                 (Scale.v G))
                                               have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q23) _ (Tropic.Mag.plus _ _ _ _ q24 _ q52)
                                               have q55 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 25 rfl rfl) _ _
                                                 (@Tropic.spot_intro q5 _ 4 q2 25 rfl rfl) q3 q10 _ q53 (@Tropic.checked q5 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :)
                                               have q56 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q55)
                                               have q57 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q56
                                               have q59 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q12 _ (@Tropic.spot_intro q5 q14 0 q12 25 rfl rfl) q11 _
                                                 (Tropic.spot_intro q5 q14 2 q11 25 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
                                               have q62 := Tropic.spot_intro q5 q14 3 (Scale.R.val (cash cool G) ^ 2 :) 25 rfl rfl
                                               let q64 := Scale.R.val (Scale.res G (Scale.v polish))
                                               have q66 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q64 _ q15) 3
                                               have q71 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q14 q64 _ (Tropic.Mag.negUnit _ _ _ q22)) 2
                                               have q74 := Tropic.Mag.strong _ _ q64 _ _ _ (Tropic.spot_intro q5 q14 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@Q_large _))) q10
                                               have q97 := fun (q1 : (¬Grow (peak G) (cash cool G ^ 2) 1 :)) => have q65 := (fun (q63 : (Tropic.Cmp q5 q64 (Scale.R.val (cash cool G) ^ 2) q6 :)) => q1 (@Iff.mpr _ _
                                                 (@RTrop.grow G _ _ _) q63) :); have q69 := (fun (q67 : Tropic.Good q5 false false q11) => Tropic.Step.cmp_z _ _ _ _ q65 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q11 _ 1 rfl) q67) :);
                                                 have q70 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q14 2 q11 25 rfl rfl) _ _ q62 _ rfl q69 :); have q72 := (Tropic.Mag.ofUnit _ _ q64 _ q70 :);
                                                 have q73 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q72 _ q71) :); have q86 := (fun (q60 : Tropic.Cmp q5 q26 q11 q2) => have q78 := (fun (q61 : Tropic.Cmp q5 q26 q2 q13) =>
                                                 have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q14 q64 _ (@Tropic.Mag.weak q5 q14 q64 q26 q11 _ (Tropic.spot_intro q5 q14 2 q11 25 rfl rfl) q2 _
                                                 (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) q60 q69 (@Tropic.Mag.twoMark q5 q64)) 2) _ (@Tropic.Mag.times q5 q14 q64 _ (@Tropic.Mag.weak q5 q14 q64 q26 q2 _
                                                 (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) q13 _ (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) q61 (@Tropic.Step.cmp_link q5 q26 q11 q2 q60 q69) (@Tropic.Mag.twoMark q5 q64)) 2) :);
                                                 have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q74 2) _ q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 25 rfl rfl) _ _ q62 q65 q10 _
                                                 (Tropic.Mag.plus _ _ _ _ q73 _ q76) (@Tropic.checked q5 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                 (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q79 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 q29) :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q2 _ (@Tropic.Lin.radd q5 q14 _ _ q28 q13 _
                                                 (Tropic.spot_intro q5 q14 6 q13 25 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 q13))) _ q80 :); have q84 := (fun (q82 : Tropic.Good q5 true true q2) =>
                                                 Tropic.Step.cmp_link _ _ _ _ q60 q69 (Tropic.Step.sign_zero q5 q2 (And.left q46) q82) :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 25 4))
                                                 (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) q81 0
                                                 (@Tropic.checked q5 q14 _ 25 rfl rfl) q84 :) :); have q87 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 4 q2 25 rfl rfl) q86 :); have q91 := (fun
                                                 (q58 : ¬Tropic.Cmp q5 q26 q11 q12) => have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 0 q12 25 rfl rfl) q58 :); have q89 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q87 (Tropic.Pack.spot (Nat.pow 25 0)) q88 :); (Tropic.Lin.finish q5 q14 false q11 true (Tropic.Pack.spot (Nat.pow 25 2))
                                                 (Tropic.spot_intro q5 q14 2 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 2)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 0))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q59 _ q89) 0 (@Tropic.checked q5 q14 _ 25 rfl rfl) q69 :) :); have q92 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q69 :);
                                                 have q93 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q14 1 q6 25 rfl rfl) _ _ q62 q65 q10 :); have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q5 q14 _ _
                                                 (@Tropic.Mag.strong q5 q14 _ _ q12 _ (Tropic.spot_intro q5 q14 0 q12 25 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 1 q6 25 rfl rfl) q57 q92) _ (@Tropic.Mag.times q5 q14 _ _
                                                 (@Tropic.Mag.weak q5 q14 _ q26 q11 _ (Tropic.spot_intro q5 q14 2 q11 25 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 0 q12 25 rfl rfl) (Classical.byContradiction q91) q69 (Tropic.Mag.twoMark q5
                                                 (Scale.v G))) 2)) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.negUnit q5 q14 _ q15)) _
                                                 (@Tropic.Mag.ofUnit q5 q14 _ _ q70)) _ q94 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q57 q92 _ q95
                                                 (@Tropic.checked q5 q14 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :)
                                               exact Classical.byContradiction q97)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := cash cool G ^ 2
     let q3 := Ray.pair (e.tok (ipair (readName r) plus)) (e.tok (ipair (readName t) plus))
     let q4 := q2 * q3
     let q5 := Ray.pair (d.tok (ipair (readName r) plus)) (d.tok (ipair (readName t) plus))
     let q6 := q2 * q5
     have q7 := @Scale.instIsStrictOrderedRingR G
     let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
     let q9 := Scale.res G (Scale.v polish)
     let q10 := Tropic.Step.one q8
     let q11 := q3 - q5
     have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (p r t)
     let q15 := q4 - q6
     let q16 := Tropic.Op.mul q8 q2 q11
     let q19 := Scale.res G cool.val
     have q20 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
     have q21 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q19 _ _ _ 1 1 q20
     have q22 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     have q23 := Tropic.X.NF.mul _ q19 q19 q2 _ _ _ (Tropic.Op.powTwo q8 q19) (Tropic.X.NF.atom q8 q19) (Tropic.X.NF.atom q8 q19) q22
     let q24 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q3 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
     have q25 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q8) q24
     have q26 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q19 _ _ _ 2 q25
     have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
     let q28 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q5 1 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8))
     have q29 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q8) q28
     have q30 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q19 _ _ _ 2 q29
     have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 (@Eq.refl Bool true)
     let q32 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q19 2 q24)
     let q33 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q19 2 q28
     have q34 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q8) q32 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q33)
     have q35 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q27 q31 q34
     have q36 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q37 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q24
     have q38 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q8) q37
     have q39 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q36 q38
     have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q5) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q5) q39
     have q41 := Tropic.X.NF.mul _ q2 q11 q16 _ _ _ (@Eq.refl (Scale.R G) q16) q23 q40 q35
     let q42 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q8) q19 2 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q8)))
     have q43 := Tropic.X.NF.mul q8 q2 q3 q4 q42 q37 q32 rfl q23 (Tropic.X.NF.atom q8 q3) q27
     have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
     have q45 := Tropic.X.NF.mul q8 q2 q5 q6 q42 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q28) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q33) rfl q23 (Tropic.X.NF.atom q8 q5) q44
     have q46 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q8) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q47 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q8) q32
     have q48 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q46 q47
     have q49 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q6) q43 q45 q48
     let q56 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q2) fun h => q16)) }
     have q57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q56 1 q10 13 rfl rfl)
     have q58 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q57)
     have q70 := Tropic.checked q8 q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
     have q72 := fun (q1 : ¬AlmostEq (peak G) q4 q6) => have q18 := (fun (q17 : ¬Tropic.Cmp q8 q9 q10 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q52 := (fun (q14 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q15 q16) =>
       have q50 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q41 q14) q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q12) q50 :) :);
       have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q55 := (fun (q13 : Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q53
       (Tropic.Step.prod_right q8 q2 q11 q16 rfl q13) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q56 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q8 q56 2 q15 13 rfl rfl) (Classical.byContradiction q18)
       (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q8 q9) :); have q62 := (fun (q60 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q53
       (Tropic.Step.prod_left q8 q2 q11 q16 rfl q60) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q56 3 q2 13 rfl rfl) _ _ (Tropic.spot_intro q8 q56 1 q10 13 rfl rfl) this q62 (Tropic.Mag.rootMark q8 q9) :);
       have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q56 2 q15 13 rfl rfl) _ _ (Tropic.spot_intro q8 q56 4 q16 13 rfl rfl) (Classical.byContradiction q52) q53 (Tropic.Mag.twoMark q8 q9) :);
       have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q53 :); have q66 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q56 3 q2 13 rfl rfl) _ _ (Tropic.spot_intro q8 q56 0 q11 13 rfl rfl) _ _
       (Tropic.spot_intro q8 q56 4 q16 13 rfl rfl) (@Eq.refl (Scale.R G) q16) q65 :); have q67 := (Tropic.Mag.ofUnit q8 q56 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q66 :); have q68 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q67 _ q64) :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q59) _ q68 :);
       have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q56 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q56 1 q10 13 rfl rfl) q12 q55 _ q69 q70 :); (Tropic.Mag.finish _ _ q71 :)
     exact Classical.byContradiction q72)
  have py (r) : (e.Y r plus).energy =ₐ[peak G] (d.Y r plus).energy := pair r r
  have px (u) : (e.X u plus).energy =ₐ[peak G] (d.X u plus).energy := py {u}
  have burn_le u b : (burn (e.X u plus) b).val ≤ₐ[polish.v]
      1 * (burn (d.X u plus) b).val := cost.excess _ _ _
  have xy (r s t) :
      (e.Y r plus).d2 (e.Y s plus + e.Y t plus) =ₐ[peak G]
        (d.Y r plus).d2 (d.Y s plus + d.Y t plus) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Y e r plus
     let q3 := Y e s plus
     let q4 := Y e t plus
     let q5 := Ray.d2 q2 (q3 + q4)
     let q6 := Y d r plus
     let q7 := Y d s plus
     let q8 := Y d t plus
     let q9 := Ray.d2 q6 (q7 + q8)
     have q10 := @Scale.instIsStrictOrderedRingR G
     let q11 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q10 }
     let q12 := Scale.res G (Scale.v polish)
     let q13 := Tropic.Step.one q11
     let q14 := Ray.pair q4 q2
     let q15 := Ray.pair q8 q6
     let q16 := q14 - q15
     have q17 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q16) (@Iff.refl _) (pair t r)
     let q19 := Tropic.Step.two q11
     let q20 := q5 - q9
     have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q22 := Ray.pair q7 q8
     let q23 := 2 * q22
     let q24 := Ray.pair q7 q6
     let q25 := q24 + q15
     let q26 := q9 - (Ray.energy q6 + (Ray.energy q7 + Ray.energy q8 + q23) - 2 * q25)
     let q27 := Ray.energy q3
     let q28 := Ray.energy q4
     let q29 := q27 + q28
     let q30 := Ray.pair q3 q4
     let q31 := 2 * q30
     let q32 := q29 + q31
     let q33 := Ray.energy q2
     let q34 := q33 + q32
     let q35 := Ray.pair q3 q2
     let q36 := q35 + q14
     let q37 := q5 - (q34 - 2 * q36)
     let q38 := q33 - Ray.energy q6
     let q39 := q27 - Ray.energy q7
     let q40 := q28 - Ray.energy q8
     let q41 := q30 - q22
     let q42 := q35 - q24
     let q43 : (Tropic.Basis q11) := { base := 97, env := Tropic.fork q11 18 (Tropic.fork q11 8 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q16) fun h => q13) (Tropic.fork q11 2 (fun h => q20) fun h => q9))
                                         (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => q5) fun h => Ray.energy q7) (Tropic.fork q11 6 (fun h => Ray.energy q8) (Tropic.fork q11 7 (fun h => Ray.energy q7 + Ray.energy q8) fun h => q23))))
                                         (Tropic.fork q11 13 (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q22) fun h => Ray.energy q7 + Ray.energy q8 + q23) (Tropic.fork q11 11 (fun h => Ray.energy q6) (Tropic.fork q11 12 (fun h =>
                                         Ray.energy q6 + (Ray.energy q7 + Ray.energy q8 + q23)) fun h => q24))) (Tropic.fork q11 15 (Tropic.fork q11 14 (fun h => q15) fun h => q25) (Tropic.fork q11 16 (fun h => 2 * q25) (Tropic.fork q11 17
                                         (fun h => Ray.energy q6 + (Ray.energy q7 + Ray.energy q8 + q23) - 2 * q25) fun h => q26))))) (Tropic.fork q11 27 (Tropic.fork q11 22 (Tropic.fork q11 20 (Tropic.fork q11 19 (fun h => q27) fun h =>
       q28) (Tropic.fork q11 21 (fun h => q29) fun h => q31)) (Tropic.fork q11 24 (Tropic.fork q11 23 (fun h => q30) fun h => q32) (Tropic.fork q11 25 (fun h => q33) (Tropic.fork q11 26 (fun h => q34) fun h => q35)))) (Tropic.fork q11 32
       (Tropic.fork q11 29 (Tropic.fork q11 28 (fun h => q14) fun h => q36) (Tropic.fork q11 30 (fun h => 2 * q36) (Tropic.fork q11 31 (fun h => q34 - 2 * q36) fun h => q37))) (Tropic.fork q11 34 (Tropic.fork q11 33 (fun h => q38) fun h =>
       q39) (Tropic.fork q11 35 (fun h => q40) (Tropic.fork q11 36 (fun h => q41) fun h => q42))))) }
     have q44 := Tropic.Op.scaleMul q11 2 q22 q23 1 2 rfl (Tropic.Op.castRow q11 2)
     have q45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q43 8 q23 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 9 q22 97 rfl rfl) _ _ q44
     have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q45) _ (@Tropic.Lin.rzPlus q11 q43 _ (@Tropic.Lin.radd q11 q43 _ _ (@Tropic.spot_intro q11 q43 7 _ 97 rfl rfl) q23 _ (Tropic.spot_intro q11 q43 8 q23 97 rfl rfl) _ _
       (@Tropic.spot_intro q11 q43 10 _ 97 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q43 _ _ (@Tropic.spot_intro q11 q43 11 _ 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 10 _ 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 12 _ 97 rfl rfl) rfl))
     have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 _ _ (@Tropic.Lin.radd q11 _ q20 _ (@Tropic.spot_intro q11 _ 2 q20 97 rfl rfl) q9 _ (@Tropic.spot_intro q11 _ 3 q9 97 rfl rfl) q5 _ (@Tropic.spot_intro q11 _ 4 q5 97 rfl rfl)
       (@Tropic.Op.subRow q11 q5 q9)) _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 5 _ 97 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 6 _ 97 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 7 _ 97 rfl rfl) rfl)) _ q46
     have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q43 13 q24 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 14 q15 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 15 q25 97 rfl rfl) (@Eq.refl (Scale.R G) q25)
     have q49 := Tropic.Lin.rzNeg q11 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 13)) (Tropic.Pack.spot (Nat.pow 97 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 15)))) q48
     have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q11 q43 _ _ (@Tropic.spot_intro q11 q43 16 _ 97 rfl rfl) q25 _ (Tropic.spot_intro q11 q43 15 q25 97 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q25 _ 1 2 rfl
       (Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.radd q11 q43 _ _ (@Tropic.spot_intro q11 q43 17 _ 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 16 _ 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 12 _ 97 rfl rfl)
       (@Tropic.Op.subRow q11 _ _)))
     have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q49 2) _ q50
     have q52 := Tropic.Op.scaleMul q11 2 q30 q31 1 2 rfl (Tropic.Op.castRow q11 2)
     have q53 := Tropic.Lin.rscale q11 q43 q31 (Tropic.Pack.spot (Nat.pow 97 22)) (Tropic.spot_intro q11 q43 22 q31 97 rfl rfl) q30 (Tropic.Pack.spot (Nat.pow 97 23)) (Tropic.spot_intro q11 q43 23 q30 97 rfl rfl) 1 2 q52
     have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q43 19 q27 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 20 q28 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 21 q29 97 rfl rfl) (@Eq.refl (Scale.R G) q29)
     have q55 := Tropic.Lin.rzNeg q11 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 19)) (Tropic.Pack.spot (Nat.pow 97 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 21)))) q54
     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q43 q26 _ (@Tropic.spot_intro q11 q43 18 q26 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 17 _ 97 rfl rfl) q9 _ (@Tropic.spot_intro q11 q43 3 q9 97 rfl rfl)
       (@Tropic.Op.subRow q11 q9 _)) _ (Tropic.Lin.rzPlus _ _ _ q55 _ q53)
     have q57 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q56)
     have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q43 25 q33 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 24 q32 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 26 q34 97 rfl rfl) (@Eq.refl (Scale.R G) q34)
     have q59 := Tropic.Lin.rzNeg q11 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 25)) (Tropic.Pack.spot (Nat.pow 97 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 26)))) q58
     have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q43 27 q35 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 28 q14 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 29 q36 97 rfl rfl) (@Eq.refl (Scale.R G) q36)
     have q61 := Tropic.Lin.rzTimes q11 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 27)) (Tropic.Pack.spot (Nat.pow 97 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 29)))) q60 2
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.radd q11 q43 q29 _ (Tropic.spot_intro q11 q43 21 q29 97 rfl rfl) q31 _ (Tropic.spot_intro q11 q43 22 q31 97 rfl rfl) q32 _
       (@Tropic.spot_intro q11 q43 24 q32 97 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q59 _ q61)
     have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q43 _ _ (@Tropic.spot_intro q11 q43 31 _ 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 30 _ 97 rfl rfl) q34 _ (Tropic.spot_intro q11 q43 26 q34 97 rfl rfl)
       (@Tropic.Op.subRow q11 q34 _)) _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.radd q11 q43 q37 _ (@Tropic.spot_intro q11 q43 32 q37 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 31 _ 97 rfl rfl) q5 _
       (@Tropic.spot_intro q11 q43 4 q5 97 rfl rfl) (@Tropic.Op.subRow q11 q5 _)))
     have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.rscale q11 q43 _ _ (@Tropic.spot_intro q11 q43 30 _ 97 rfl rfl) q36 _ (Tropic.spot_intro q11 q43 29 q36 97 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q11 _ q36 _ 1 2 rfl (Tropic.Op.castRow q11 2)))) _ q63
     have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.radd q11 q43 q39 _ (@Tropic.spot_intro q11 q43 34 q39 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 5 _ 97 rfl rfl) q27 _
       (Tropic.spot_intro q11 q43 19 q27 97 rfl rfl) (@Tropic.Op.subRow q11 q27 _))) _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.radd q11 q43 q40 _ (@Tropic.spot_intro q11 q43 35 q40 97 rfl rfl) _ _
       (@Tropic.spot_intro q11 q43 6 _ 97 rfl rfl) q28 _ (Tropic.spot_intro q11 q43 20 q28 97 rfl rfl) (@Tropic.Op.subRow q11 q28 _)))
     have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.radd q11 q43 q38 _ (@Tropic.spot_intro q11 q43 33 q38 97 rfl rfl) _ _ (@Tropic.spot_intro q11 q43 11 _ 97 rfl rfl) q33 _
       (Tropic.spot_intro q11 q43 25 q33 97 rfl rfl) (@Tropic.Op.subRow q11 q33 _))) _ q65
     have q67 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q43 _ (@Tropic.Lin.radd q11 q43 q41 _ (@Tropic.spot_intro q11 q43 36 q41 97 rfl rfl) q22 _ (Tropic.spot_intro q11 q43 9 q22 97 rfl rfl) q30 _
       (Tropic.spot_intro q11 q43 23 q30 97 rfl rfl) (@Tropic.Op.subRow q11 q30 q22))) 2
     have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q43 _ (@Tropic.Lin.radd q11 q43 q42 _ (@Tropic.spot_intro q11 q43 37 q42 97 rfl rfl) q24 _ (Tropic.spot_intro q11 q43 13 q24 97 rfl rfl) q35 _
       (Tropic.spot_intro q11 q43 27 q35 97 rfl rfl) (@Tropic.Op.subRow q11 q35 q24)) 2) _ (@Tropic.Lin.rzTimes q11 q43 _ (@Tropic.Lin.radd q11 q43 q16 _ (@Tropic.spot_intro q11 q43 0 q16 97 rfl rfl) q15 _
       (Tropic.spot_intro q11 q43 14 q15 97 rfl rfl) q14 _ (Tropic.spot_intro q11 q43 28 q14 97 rfl rfl) (@Tropic.Op.subRow q11 q14 q15)) 2)
     have q69 := Tropic.Lin.rzPlus _ _ _ q66 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q68)
     have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q64) _ q69
     have q71 := Tropic.Lin.ofZero _ _ false q20 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q70)
     have q73 := mixed (Bay.Beam.fst (@Y_beam _ qi1 κ C E d r plus)) (Bay.Beam.fst (@Y_beam _ qi1 κ C E d s plus)) (Bay.Beam.span (@Y_beam _ qi1 κ C E d t plus))
     have q74 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q26) (@Iff.refl _) q73
     have q80 := Tropic.checked q11 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 2)))))) 97 rfl rfl
     have q86 := mixed (Bay.Beam.fst (@Y_beam _ qi1 κ C D e r plus)) (Bay.Beam.fst (@Y_beam _ qi1 κ C D e s plus)) (Bay.Beam.span (@Y_beam _ qi1 κ C D e t plus))
     have q87 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q37) (@Iff.refl _) q86
     have q92 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q38) (@Iff.refl _) (py r)
     have q98 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q39) (@Iff.refl _) (py s)
     have q103 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q40) (@Iff.refl _) (py t)
     have q109 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q41) (@Iff.refl _) (pair s t)
     have q115 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q42) (@Iff.refl _) (pair s r)
     have q129 := fun (q1 : ¬AlmostEq (peak G) q5 q9) => have q76 := (fun (q75 : ¬Tropic.Cmp q11 q12 q13 q20) => q1 (@Iff.mpr _ _ (@Iff.refl _) q75) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76)
       (Tropic.Step.cmp_z _ _ _ _ q17) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) (Classical.byContradiction q76)
       (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rootMark q11 q12) :); have q82 := (fun (q72 : Tropic.Cmp q11 q19 q20 q26) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) _ _
       (Tropic.spot_intro q11 q43 18 q26 97 rfl rfl) q72 q77 (Tropic.Mag.twoMark q11 q12) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q43 18 q26 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) q74
       (Tropic.Step.cmp_link _ _ _ _ q72 q77) _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) q80 :); (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Lin.ofSmall q11 q43 false q20 true q26 (Tropic.Pack.spot (Nat.pow 97 18))
       (Tropic.spot_intro q11 q43 18 q26 97 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 18))) q83 :); have q89 := (fun (q85 : Tropic.Cmp q11 q19 q20 q37) =>
       have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q43 32 q37 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) q87 (Tropic.Step.cmp_link _ _ _ _ q85 q77) _ (@Tropic.Mag.plus q11 q43 q12 _ q78 _
       (@Tropic.Mag.weak q11 q43 q12 q19 q20 _ (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) q37 _ (Tropic.spot_intro q11 q43 32 q37 97 rfl rfl) q85 q77 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q43 _ 97 rfl rfl) :);
       (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall q11 q43 false q20 false q37 (Tropic.Pack.spot (Nat.pow 97 32)) (Tropic.spot_intro q11 q43 32 q37 97 rfl rfl) q89 :); have q94 := (fun
       (q91 : Tropic.Cmp q11 q19 q20 q38) => have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q43 33 q38 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) q92 (Tropic.Step.cmp_link _ _ _ _ q91 q77) _
       (@Tropic.Mag.plus q11 q43 q12 _ q78 _ (@Tropic.Mag.weak q11 q43 q12 q19 q20 _ (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) q38 _ (Tropic.spot_intro q11 q43 33 q38 97 rfl rfl) q91 q77 (Tropic.Mag.twoMark q11 q12)))
       (@Tropic.checked q11 q43 _ 97 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Lin.ofSmall q11 q43 false q20 false q38 (Tropic.Pack.spot (Nat.pow 97 33)) (Tropic.spot_intro q11 q43 33 q38 97 rfl rfl) q94 :);
       have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 97 32)) q90 (Tropic.Pack.spot (Nat.pow 97 33)) q95 :); have q100 := (fun (q97 : Tropic.Cmp q11 q19 q20 q39) => have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q43 34 q39 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) q98 (Tropic.Step.cmp_link _ _ _ _ q97 q77) _ (@Tropic.Mag.plus q11 q43 q12 _ q78 _ (@Tropic.Mag.weak q11 q43 q12 q19 q20 _
       (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) q39 _ (Tropic.spot_intro q11 q43 34 q39 97 rfl rfl) q97 q77 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q43 _ 97 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :) :);
       have q101 := (Tropic.Lin.ofSmall q11 q43 false q20 false q39 (Tropic.Pack.spot (Nat.pow 97 34)) (Tropic.spot_intro q11 q43 34 q39 97 rfl rfl) q100 :); have q105 := (fun (q102 : Tropic.Cmp q11 q19 q20 q40) =>
       have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q43 35 q40 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) q103 (Tropic.Step.cmp_link _ _ _ _ q102 q77) _ (@Tropic.Mag.plus q11 q43 q12 _ q78 _
       (@Tropic.Mag.weak q11 q43 q12 q19 q20 _ (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) q40 _ (Tropic.spot_intro q11 q43 35 q40 97 rfl rfl) q102 q77 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q43 _ 97 rfl rfl) :);
       (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofSmall q11 q43 false q20 false q40 (Tropic.Pack.spot (Nat.pow 97 35)) (Tropic.spot_intro q11 q43 35 q40 97 rfl rfl) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 97 34)) q101 (Tropic.Pack.spot (Nat.pow 97 35)) q106 :); have q111 := (fun (q108 : Tropic.Cmp q11 q19 q20 q41) => have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q43 36 q41 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) q109 (Tropic.Step.cmp_link _ _ _ _ q108 q77) _ (@Tropic.Mag.plus q11 q43 q12 _ q78 _ (@Tropic.Mag.weak q11 q43 q12 q19 q20 _
       (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) q41 _ (Tropic.spot_intro q11 q43 36 q41 97 rfl rfl) q108 q77 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q43 _ 97 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :);
       have q112 := (Tropic.Lin.ofSmall q11 q43 false q20 false q41 (Tropic.Pack.spot (Nat.pow 97 36)) (Tropic.spot_intro q11 q43 36 q41 97 rfl rfl) q111 :); have q113 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 97 36)) q112 2 :); have q117 := (fun (q114 : Tropic.Cmp q11 q19 q20 q42) => have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q43 37 q42 97 rfl rfl) _ _ (Tropic.spot_intro q11 q43 1 q13 97 rfl rfl) q115
       (Tropic.Step.cmp_link _ _ _ _ q114 q77) _ (@Tropic.Mag.plus q11 q43 q12 _ q78 _ (@Tropic.Mag.weak q11 q43 q12 q19 q20 _ (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) q42 _ (Tropic.spot_intro q11 q43 37 q42 97 rfl rfl) q114 q77
       (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q43 _ 97 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofSmall q11 q43 false q20 true q42 (Tropic.Pack.spot (Nat.pow 97 37))
       (Tropic.spot_intro q11 q43 37 q42 97 rfl rfl) q117 :); have q119 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 37))) q118 2 :); have q126 := (fun (q18 : ¬Tropic.Cmp q11 q19 q20 q16) =>
       have q120 := (Tropic.Lin.ofSmall q11 q43 false q20 true q16 (Tropic.Pack.spot (Nat.pow 97 0)) (Tropic.spot_intro q11 q43 0 q16 97 rfl rfl) q18 :); have q121 := (Tropic.Lin.times q11 q43 false q20 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 97 0))) q120 2 :); have q122 := (Tropic.Lin.plus q11 q43 false q20 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 37))) 2) q119 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 97 0))) 2) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ q107 _ (Tropic.Lin.plus _ _ _ _ _ q113 _ q122) :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q96) _ q123 :);
       (Tropic.Lin.finish q11 q43 false q20 false (Tropic.Pack.spot (Nat.pow 97 2)) (@Tropic.spot_intro q11 _ 2 q20 97 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 2)) (Tropic.Pack.spot (Nat.pow 97 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 97 5)) (Tropic.Pack.spot (Nat.pow 97 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 8)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 7)) (Tropic.Pack.spot (Nat.pow 97 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 97 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 11)) (Tropic.Pack.spot (Nat.pow 97 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 13)) (Tropic.Pack.spot (Nat.pow 97 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 15))))) 2) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 15)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 97 17)) (Tropic.Pack.spot (Nat.pow 97 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 18)) (Tropic.Pack.spot
       (Nat.pow 97 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 19)) (Tropic.Pack.spot (Nat.pow 97 20))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 97 21))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 23)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 21)) (Tropic.Pack.spot (Nat.pow 97 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 24))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 25)) (Tropic.Pack.spot (Nat.pow 97 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 26))))) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 27)) (Tropic.Pack.spot (Nat.pow 97 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 29)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 97 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 29)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 31)) (Tropic.Pack.spot
       (Nat.pow 97 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 32)) (Tropic.Pack.spot (Nat.pow 97 31))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 97 4)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 33)) (Tropic.Pack.spot (Nat.pow 97 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 97 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 34)) (Tropic.Pack.spot (Nat.pow 97 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 19)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 35)) (Tropic.Pack.spot (Nat.pow 97 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 20))))))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 36)) (Tropic.Pack.spot (Nat.pow 97 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 23))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 37)) (Tropic.Pack.spot (Nat.pow 97 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 27)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 97 0)) (Tropic.Pack.spot (Nat.pow 97 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 28)))) 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 18)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 97 32)) (Tropic.Pack.spot (Nat.pow 97 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 34)) (Tropic.Pack.spot (Nat.pow 97 35))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 97 36)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 37))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 0))) 2))))) q124 0
       (@Tropic.checked q11 q43 _ 97 rfl rfl) q77 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q126) q77 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 97 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 97 rfl rfl) q17 q127 _ (@Tropic.Mag.plus q11 q43 q12 _ q78 _ (@Tropic.Mag.weak q11 q43 q12 q19 q20 _ (Tropic.spot_intro q11 q43 2 q20 97 rfl rfl) q16 _ (Tropic.spot_intro q11 q43 0 q16 97 rfl rfl)
       (Classical.byContradiction q126) q77 (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q43 _ 97 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :)
     exact Classical.byContradiction q129)
  constructor
  · intro r u k
    have : (e.Y (markMore r u) plus).d2 (e.Y r plus + e.X u plus) =ₐ[peak G]
        (d.Y (markMore r u) plus).d2 (d.Y r plus + d.X u plus) := xy _ r {u}
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Q 506000000
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
     let q9 := Scale.v polish
     have q10 := Tropic.Step.cmp_link q5 q9 (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q12 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q11)
     let q13 := Scale.R.val (Scale.res G q2)
     let q14 := q2 - q13
     let q15 := Tropic.Step.cost q5 q13
     let q16 := Tropic.Step.cost q5 q9
     let q17 := Scale.R.val (Scale.res G q9)
     have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q19 := Tropic.Op.sub q5 2 q9
     let q20 := Ray.d2 (Y e (markMore r u) plus) (Y e r plus + X e u plus)
     let q21 := Scale.R.val q20
     let q22 := Scale.R.val (Ray.d2 (Y d (markMore r u) plus) (Y d r plus + X d u plus))
     let q23 := q21 - q22
     let q24 := q9 - q17
     let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q22
     let q26 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q6) (Tropic.fork q5 2 (fun h => q15) (Tropic.fork q5 3 (fun h => q13) fun h =>
                                        Q 510000000))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q2) fun h => Tropic.Step.cost q5 q2) (Tropic.fork q5 7 (fun h => Q 509000000) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5
                                        (Q 509000000)) fun h => q16)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q17) fun h => q17) (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h =>
       q19) fun h => q23))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => q21) (Tropic.fork q5 16 (fun h => q24) fun h => 2)) (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => q25) fun h => Tropic.Step.zero q5)))) }
     have q27 := Tropic.spot_intro q5 q26 4 (Q 510000000) 15 rfl rfl
     have q28 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q2)
     have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
     have q30 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) q29
     have q31 := Tropic.checked q5 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
     have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q27 q12 q10 _ q30 q31
     have q35 := fun (q33 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q2 true q33)
     let q36 := Tropic.Step.two q5
     have q37 := Tropic.spot_intro q5 q26 6 (Tropic.Step.cost q5 q2) 15 rfl rfl
     have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q2)
     have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q5 q2) q35 q38
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q26 _ q2 _ (@Tropic.spot_intro q5 q26 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 q28)) _ q39
     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q26 _ _ (@Tropic.Mag.ofOne q5 q26 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl))) _ q40
     have q43 := Tropic.spot_intro q5 q26 7 (Q 509000000) 15 rfl rfl
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q26 _ _ (@Tropic.Mag.ofOne q5 q26 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.marked q5 q26 _ _ _
       (@Tropic.spot_intro q5 q26 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ (@Tropic.Mag.weak q5 q26 _ q36 _ _ q43 _ _ (@Tropic.spot_intro q5 q26 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q5 _)
       (Tropic.Step.cmp_z _ _ _ _ q8) q38))
     have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q44 (@Tropic.checked q5 q26 _ 15 rfl rfl)
     have q47 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q3 q10 _ q41
       (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q42) q45 :); (Tropic.Mag.finish _ _ q46 :)
     have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q47)
     have q49 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q48
     have q51 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q14 _ (@Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q2 _
       (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q13)))
     have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Op.subRow q5 q9 q17)
     have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q26 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
     have q58 := fun (q56 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q56)
     have q59 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (Classical.byContradiction q58)
     have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q59 2
     have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q55) _ q60
     have q65 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
     have q66 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q65)
     have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q27 q12 q10 _ q66 q31
     have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl)
     have q70 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q69)
     have q73 := fun (q71 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
     have q78 := fun (q68 : Tropic.Cmp q5 q36 q16 q6) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q68 q73 (Tropic.Mag.twoMark q5 q2) :);
       have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q70 _ q74) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _
       (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q76
       (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
     have q79 := Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_ub _ _ q78) q73
     have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q79 (@Tropic.Mag.leftMark q5 _ _ _ q65)
     have q83 := fun (q64 : ¬Tropic.Cmp q5 (Scale.v G) q9 q6) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q64 q10 _ q80
       (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q81) :)
     have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q83)
     have q85 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q24) (@Iff.refl _) q84
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _
       (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
     have q92 := fun (q88 : Tropic.Cmp q5 q36 q9 q6) => have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ (@Tropic.Mag.plus q5 q26 q2 _ q70 _ (@Tropic.Mag.plus q5 q26 q2 _
       (@Tropic.Mag.weak q5 q26 q2 q36 q16 _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q26 q2 q36 q9 _
       (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q88 q79 (Tropic.Mag.twoMark q5 q2)))) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _
       (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q90
       (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
     have q93 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q92
     have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q93 2
     have q99 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q26 _ (@Tropic.Lin.rscale q5 q26 _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
       (@Tropic.Lin.radd q5 q26 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
     have q101 := @Iff.mp _ (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (QS 509000000))
     have q102 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q101
     have q105 := fun (q98 : ¬Tropic.Promo q5 true q6 q9) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 12))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q102 :); (Tropic.Lin.finish q5 q26 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                                                                                                (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) 1
                                                                                                (@Tropic.checked q5 q26 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q106 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q105)
     have q108 := fun (q86 : ¬Tropic.Cmp q5 q36 q9 q19) => have q95 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q86 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot
       (Nat.pow 15 13)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q87) _ q96 :);
       (Tropic.Lin.finish q5 q26 true q9 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q97 0
          (@Tropic.checked q5 q26 _ 15 rfl rfl) q106 :)
     have q109 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79
     have q111 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
     have q112 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl)
     have q113 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q5 (Scale.v G))
     have q117 := fun (q63 : Tropic.Promo q5 true q19 q24) => have q110 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63) q109 :); have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.plus q5 q26 _ _
       (@Tropic.Mag.weak q5 q26 _ q36 q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) (Classical.byContradiction q108) q79 (Tropic.Mag.twoMark q5 (Scale.v G))) _
       (@Tropic.Mag.weak q5 q26 _ q36 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q24 _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q63) q109 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
       have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q85 q110 _ q115 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :)
     have q118 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 16 q24 15 rfl rfl) q117
     have q122 := fun (q120 : Tropic.Good q5 true false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79 (Tropic.Step.sign_zero _ _ q120 q101)
     have q124 := fun (q53 : ¬Tropic.Promo q5 true q19 q17) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) q53 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 11))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q118 :); (Tropic.Lin.finish q5 q26 true q19 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                               (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))))
                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q119) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q122 :)
     have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
     have q126 := Tropic.spot_intro q5 q26 10 (Tropic.Step.cost q5 q17) 15 rfl rfl
     have q127 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 q17)
     have q128 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) _ _ q126 (Tropic.Step.cost_lb q5 q17) (Tropic.Step.cmp_link _ q36 _ _ q125 q109) q127
     have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q26 _ q17 _ (@Tropic.spot_intro q5 q26 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 q17 (@Tropic.Mag.rootMark q5 _))) _ q128
     have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q16 _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl)
       (Tropic.Step.cost_ub _ _ q78) q73 q127) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q9 _ (Tropic.spot_intro q5 q26 12 q9 15 rfl rfl) q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl)
       (Classical.byContradiction q108) q79 q127) _ (@Tropic.Mag.weak q5 q26 _ q36 q19 _ (Tropic.spot_intro q5 q26 13 q19 15 rfl rfl) q17 _ (Tropic.spot_intro q5 q26 11 q17 15 rfl rfl) q125 q109 q127)))
     have q131 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 9 q16 15 rfl rfl) _ q130 (@Tropic.checked q5 q26 _ 15 rfl rfl)
     have q132 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q131
     have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ q43 q8 q10 _ q132 (@Tropic.checked q5 q26 _ 15 rfl rfl)
     have q136 := fun (q134 : Tropic.Cmp q5 q17 q6 q23) => Iff.mp (@Iff.refl _) this (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q134)
     have q138 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) (Tropic.Op.subRow q5 q21 q22)
     have q139 := Tropic.Lin.rzPlus _ _ _ q138 _ (@Tropic.Lin.rzNeg q5 q26 _ (@Tropic.Lin.radd q5 q26 q25 _ (@Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _
       (@Tropic.spot_intro q5 q26 20 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q22)))
     have q140 := Tropic.spot_intro q5 q26 20 (Tropic.Step.zero q5) 15 rfl rfl
     have q141 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q140 q141)
     have q147 := fun (q145 : Tropic.Cmp q5 q13 q6 q22) => Iff.mp (@Iff.refl _) (@add _ qi1 _ _ _ _ h _ _ k) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q145)
     have q149 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q167 := @Iff.mp _ (Tropic.Good q5 true false q21) (@RTrop.le G 0 q20) (@Ray.d2_nonneg G κ C D _ _)
     have q175 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q69)
     have q178 := fun (q176 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q176)
     have q187 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
     have q190 := fun (q185 : Tropic.Promo q5 true q2 q14) => have q186 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q185) q35 :); have q188 := (Tropic.Mag.weak _ _ _ q36 _ _
       (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q185) q35 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q49 q186 _ (Tropic.Mag.plus _ _ _ _ q187 _ q188) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q189 :)
     have q191 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q190
     have q195 := fun (q183 : ¬Tropic.Promo q5 true q2 q13) => have q184 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q183 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 3))) q184 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q191 :); have q193 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q26 _ q2 _ (@Tropic.Lin.radd q5 q26 q14 _
       (@Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q13))) _ q192 :);
       (Tropic.Lin.finish q5 q26 true q2 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
          (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q193 0
          (@Tropic.checked q5 q26 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))) :)
     have q196 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q195)
     have q197 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_link _ q36 _ _ q196 q35) (Tropic.Mag.rootMark q5 q36)
     have q198 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q196 q35 (Tropic.Mag.rootMark q5 q36)
     have q200 := @Iff.mp _ (¬Tropic.Cmp q5 q36 q2 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q201 := Tropic.checked q5 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
     have q203 := fun (q174 : Tropic.Cmp q5 q36 q15 q6) => have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q174 q178 (Tropic.Mag.rootMark q5 q36) :);
       have q180 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q175 _ q179) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q181 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) q180 :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q69) _ q181 :); have q199 := (Tropic.Mag.plus _ _ _ _ q182 _ (Tropic.Mag.plus _ _ _ _ q197 _ q198) :);
       have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q200 q10 _ q199 q201 :); (Tropic.Mag.finish _ _ q202 :)
     have q204 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) (Tropic.Step.cost_ub _ _ q203) q178 q127
     have q205 := Tropic.Mag.plus _ _ _ _ q204 _ (@Tropic.Mag.marked q5 q26 _ q2 _ q37 (@Tropic.Mag.leftMark q5 _ q2 q17 (@Tropic.Mag.rootMark q5 _)))
     have q216 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q195)
     have q222 := fun (q1 : ¬Ray.Near (nGoal G) (Y e (markMore r u) plus) (Y e r plus + X e u plus)) => have q156 := (fun (q155 : ¬Grow (nGoal G) 1 q20) => q1 (@Iff.mpr _ _ (@Iff.refl _) q155) :); have q157 := (@Iff.mp _
       (Tropic.Cmp q5 q13 q6 q21) (@RTrop.grow G (nGoal G) 1 q20) (Classical.byContradiction q156) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q157 q10 (Tropic.Mag.rootMark q5 q13) :); have q163 := (fun (q144 : Tropic.Promo q5 false q21 q25) => have q154 := (fun (q148 : ¬Tropic.Cmp q5 q36 q25 q22) =>
       have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) q148 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q140 q149)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q26 _ q25 _ (@Tropic.Lin.radd q5 q26 q25 _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q22 _
       (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _ q140 (@Tropic.Op.subRow q5 _ q22))) _ q151 :); (Tropic.Lin.finish q5 q26 true q25 false (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) q152 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q144) :) :); have q158 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q144)
       (Tropic.Step.cmp_link _ _ _ _ q157 q10) :); have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q158 :); have q161 := (Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.plus q5 q26 q13 _
       (@Tropic.Mag.weak q5 q26 q13 q36 q21 _ (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q25 _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q144) (Tropic.Step.cmp_link _ _ _ _ q157 q10)
       (@Tropic.Mag.twoMark q5 q13)) _ (@Tropic.Mag.weak q5 q26 q13 q36 q25 _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) (Classical.byContradiction q154) q158
       (@Tropic.Mag.twoMark q5 q13))) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 18 q22 15 rfl rfl) _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q147 q159 _ q161 (@Tropic.checked q5 q26 _ 15 rfl rfl) :);
       (Tropic.Mag.finish _ _ q162 :) :); have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 19 q25 15 rfl rfl) q163 :); have q169 := (fun (q166 : Tropic.Good q5 true true q21) => Tropic.Step.cmp_link _ _ _ _ q157 q10
       (Tropic.Step.sign_zero _ _ q167 q166) :); have q171 := (fun (q137 : ¬Tropic.Promo q5 true q21 q23) => have q143 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) q137 :);
       have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q143 (Tropic.Pack.spot (Nat.pow 15 19)) q164 :); (Tropic.Lin.finish q5 q26 true q21 true (Tropic.Pack.spot (Nat.pow 15 15))
       (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q165) 0
       (@Tropic.checked q5 q26 _ 15 rfl rfl) q169 :) :); have q172 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q171) :); have q173 := (Tropic.Step.cmp_link _ q36 _ _ q172 (Tropic.Step.cmp_link _ _ _ _ q157 q10) :);
       have q212 := (fun (q52 : Tropic.Cmp q5 q36 q13 q2) => have q206 := (Tropic.Mag.plus _ _ _ _ q205 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q2 _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) _ _ q37
       (Tropic.Step.cost_lb q5 q2) q35 q127) _ (@Tropic.Mag.weak q5 q26 _ q36 q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q52 (Tropic.Step.cmp_link _ q36 _ _ q196 q35) q127)) :);
       have q207 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) _ q206 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); have q208 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q157 q10 q207 :); have q209 := (Tropic.Mag.plus _ _ _ _ q208 _ (@Tropic.Mag.weak q5 q26 _ q36 q21 _ (Tropic.spot_intro q5 q26 15 q21 15 rfl rfl) q23 _
       (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) q172 (Tropic.Step.cmp_link _ _ _ _ q157 q10) q127) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q26 14 q23 15 rfl rfl) _ _
       (Tropic.spot_intro q5 q26 1 q6 15 rfl rfl) q136 q173 _ q209 (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q210) :) :); have q213 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q5 q26 5 q2 15 rfl rfl) q212 :); have q218 := (fun (q50 : ¬Tropic.Promo q5 false q13 q14) => have q214 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q50 :);
       have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q213 (Tropic.Pack.spot (Nat.pow 15 0)) q214 :); (Tropic.Lin.finish q5 q26 true q13 true (Tropic.Pack.spot (Nat.pow 15 3))
       (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q215) 0 (@Tropic.checked q5 q26 _ 15 rfl rfl) q216 :) :);
       have q219 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q218) :); have q220 := (Tropic.Step.cmp_link _ q36 _ _ q219 (Tropic.Step.cmp_link _ q36 _ _ q196 q35) :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q49 q220 _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.plus q5 q26 _ _ q111 _ (@Tropic.Mag.scaleLB q5 q26 _ q13 _
       (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q26 _ _ (@Tropic.Mag.weak q5 q26 _ q36 q15 _ (Tropic.spot_intro q5 q26 2 q15 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl)
       (Tropic.Step.cost_ub _ _ q203) q178 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q26 _ q36 q13 _ (Tropic.spot_intro q5 q26 3 q13 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q26 0 q14 15 rfl rfl) q219
       (Tropic.Step.cmp_link _ q36 _ _ q196 q35) (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q221 :)
     exact Classical.byContradiction q222)
  · rw [Ray.near_zero]; (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         let q2 := Ray.energy (Y e ∅ plus)
                         let q3 := Q 506000000
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Tropic.Step.one q6
                         have q8 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                         have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
                         let q10 := Scale.v polish
                         have q11 := Tropic.Step.cmp_link q6 q10 (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                         have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                         have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
                         let q14 := Scale.R.val (Scale.res G q3)
                         let q15 := q3 - q14
                         let q16 := Tropic.Step.cost q6 q14
                         let q17 := Tropic.Step.cost q6 q10
                         let q18 := Scale.R.val (Scale.res G q10)
                         have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q20 := Tropic.Op.sub q6 2 q10
                         let q21 := Scale.R.val q2
                         let q22 := Scale.R.val (Ray.energy (Y d ∅ plus))
                         let q23 := q21 - q22
                         let q24 := q10 - q18
                         let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q22
                         let q26 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q16) (Tropic.fork q6 3 (fun h =>
                                                            q14) fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 7 (fun h => Q 509000000) (Tropic.fork q6 8 (fun h =>
                                                            Tropic.Step.cost q6 (Q 509000000)) fun h => q17)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q18) fun h => q18) (Tropic.fork q6 12
                           (fun h => q10) (Tropic.fork q6 13 (fun h => q20) fun h => q23))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q21) (Tropic.fork q6 16 (fun h => q24) fun h => 2)) (Tropic.fork q6 18 (fun h => q22)
                           (Tropic.fork q6 19 (fun h => q25) fun h => Tropic.Step.zero q6)))) }
                         have q27 := Tropic.spot_intro q6 q26 4 (Q 510000000) 15 rfl rfl
                         have q28 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3)
                         have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                         have q30 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q29
                         have q31 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
                         have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q27 q13 q11 _ q30 q31
                         have q35 := fun (q33 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _))
                           (Tropic.Step.of_zero q6 q3 true q33)
                         let q36 := Tropic.Step.two q6
                         have q37 := Tropic.spot_intro q6 q26 6 (Tropic.Step.cost q6 q3) 15 rfl rfl
                         have q38 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3)
                         have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q3) q35 q38
                         have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q3 _ (@Tropic.spot_intro q6 q26 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q3 q28)) _ q39
                         have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl))) _ q40
                         have q43 := Tropic.spot_intro q6 q26 7 (Q 509000000) 15 rfl rfl
                         have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl))) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.marked q6 q26 _ _ _
                           (@Tropic.spot_intro q6 q26 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ (@Tropic.Mag.weak q6 q26 _ q36 _ _ q43 _ _ (@Tropic.spot_intro q6 q26 8 _ 15 rfl rfl)
                           (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9) q38))
                         have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q44 (@Tropic.checked q6 q26 _ 15 rfl rfl)
                         have q47 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q4 q11 _ q41
                           (@Tropic.checked q6 q26 _ 15 rfl rfl) :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q42) q45 :); (Tropic.Mag.finish _ _ q46 :)
                         have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q47)
                         have q49 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q48
                         have q51 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q15 _ (@Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q3 _
                           (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q14)))
                         have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Op.subRow q6 q10 q18)
                         have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) 1 2
                           (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q26 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q6 _ q10)))
                         have q58 := fun (q56 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q56)
                         have q59 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (Classical.byContradiction q58)
                         have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q59 2
                         have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q55) _ q60
                         have q65 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G))
                         have q66 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q65)
                         have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q27 q13 q11 _ q66 q31
                         have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl)
                         have q70 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q69)
                         have q73 := fun (q71 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
                         have q78 := fun (q68 : Tropic.Cmp q6 q36 q17 q7) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q68 q73
                           (Tropic.Mag.twoMark q6 q3) :); have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q70 _ q74) (@Tropic.checked q6 q26 _ 15 rfl rfl) :);
                           have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q76 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
                         have q79 := Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_ub _ _ q78) q73
                         have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q79 (@Tropic.Mag.leftMark q6 _ _ _ q65)
                         have q83 := fun (q64 : ¬Tropic.Cmp q6 (Scale.v G) q10 q7) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q64 q11 _ q80
                           (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q81) :)
                         have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q83)
                         have q85 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q24) (@Iff.refl _) q84
                         have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) 1 2
                           (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _
                           (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
                         have q92 := fun (q88 : Tropic.Cmp q6 q36 q10 q7) => have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ (@Tropic.Mag.plus q6 q26 q3 _ q70 _ (@Tropic.Mag.plus q6 q26 q3 _
                           (@Tropic.Mag.weak q6 q26 q3 q36 q17 _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q6 q3)) _
                           (@Tropic.Mag.weak q6 q26 q3 q36 q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q88 q79 (Tropic.Mag.twoMark q6 q3)))) (@Tropic.checked q6 q26 _ 15 rfl rfl) :);
                           have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q90 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
                         have q93 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q92
                         have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q93 2
                         have q99 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) 1 2
                           (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q26 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 17 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q6 _ q10)))
                         have q101 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 2 q10) (Scale.two_le (QS 509000000))
                         have q102 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q101
                         have q105 := fun (q98 : ¬Tropic.Promo q6 true q7 q10) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 12))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q102 :);
                           (Tropic.Lin.finish q6 q26 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))))
                              (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) 1 (@Tropic.checked q6 q26 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
                         have q106 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q105)
                         have q108 := fun (q86 : ¬Tropic.Cmp q6 q36 q10 q20) => have q95 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q86 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q94
                           (Tropic.Pack.spot (Nat.pow 15 13)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q87) _ q96 :);
                           (Tropic.Lin.finish q6 q26 true q10 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                              (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot
                              (Nat.pow 15 13)))) q97 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) q106 :)
                         have q109 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79
                         have q111 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
                         have q112 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl)
                         have q113 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) (Tropic.Step.cost_ub _ _ q78) q73 (Tropic.Mag.twoMark q6 (Scale.v G))
                         have q117 := fun (q63 : Tropic.Promo q6 true q20 q24) => have q110 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63) q109 :); have q114 := (Tropic.Mag.plus _ _ _ _ q113 _
                           (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) (Classical.byContradiction q108) q79
                           (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q26 _ q36 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q24 _ (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q63) q109
                           (Tropic.Mag.twoMark q6 (Scale.v G)))) :); have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q111 _ q112) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q85 q110 _ q115 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :)
                         have q118 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 16 q24 15 rfl rfl) q117
                         have q122 := fun (q120 : Tropic.Good q6 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q79 (Tropic.Step.sign_zero _ _ q120 q101)
                         have q124 := fun (q53 : ¬Tropic.Promo q6 true q20 q18) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) q53 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 11))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q118 :);
                           (Tropic.Lin.finish q6 q26 true q20 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q119) 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) q122 :)
                         have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                         have q126 := Tropic.spot_intro q6 q26 10 (Tropic.Step.cost q6 q18) 15 rfl rfl
                         have q127 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 q18)
                         have q128 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) _ _ q126 (Tropic.Step.cost_lb q6 q18) (Tropic.Step.cmp_link _ q36 _ _ q125 q109) q127
                         have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q18 _ (@Tropic.spot_intro q6 q26 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _))) _ q128
                         have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q17 _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl)
                           (Tropic.Step.cost_ub _ _ q78) q73 q127) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q10 _ (Tropic.spot_intro q6 q26 12 q10 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl)
                           (Classical.byContradiction q108) q79 q127) _ (@Tropic.Mag.weak q6 q26 _ q36 q20 _ (Tropic.spot_intro q6 q26 13 q20 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q26 11 q18 15 rfl rfl) q125 q109 q127)))
                         have q131 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 15 rfl rfl) _ q130 (@Tropic.checked q6 q26 _ 15 rfl rfl)
                         have q132 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q131
                         have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ q43 q9 q11 _ q132 (@Tropic.checked q6 q26 _ 15 rfl rfl)
                         have q136 := fun (q134 : Tropic.Cmp q6 q18 q7 q23) => Iff.mp (@Iff.refl _) (py ∅) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q134)
                         have q138 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q22 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q21 15 rfl rfl) (Tropic.Op.subRow q6 q21 q22)
                         have q139 := Tropic.Lin.rzPlus _ _ _ q138 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q25 _ (@Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 18 q22 15 rfl rfl) _ _
                           (@Tropic.spot_intro q6 q26 20 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q22)))
                         have q140 := Tropic.spot_intro q6 q26 20 (Tropic.Step.zero q6) 15 rfl rfl
                         have q141 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
                         have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q140 q141)
                         have q147 := fun (q145 : Tropic.Cmp q6 q14 q7 q22) => Iff.mp (@Iff.refl _) (@Iff.mp _ _ (@Ray.near_zero G κ C E _ _) (@zero G qi1 κ C E d h)) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q145)
                         have q149 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
                         have q167 := @Iff.mp _ (Tropic.Good q6 true false q21) (@RTrop.le G 0 q2) (@Ray.energy_nonneg G κ C D (Y e ∅ plus))
                         have q175 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q69)
                         have q178 := fun (q176 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q176)
                         have q187 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
                         have q190 := fun (q185 : Tropic.Promo q6 true q3 q15) => have q186 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q185) q35 :); have q188 := (Tropic.Mag.weak _ _ _ q36 _ _
                           (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q185) q35 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                           have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q49 q186 _ (Tropic.Mag.plus _ _ _ _ q187 _ q188)
                           (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q189 :)
                         have q191 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q190
                         have q195 := fun (q183 : ¬Tropic.Promo q6 true q3 q14) => have q184 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q183 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 3))) q184 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q191 :); have q193 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q3 _ (@Tropic.Lin.radd q6 q26 q15 _
                           (@Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q192 :);
                           (Tropic.Lin.finish q6 q26 true q3 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                              (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 15 0))))) q193 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _))) :)
                         have q196 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q195)
                         have q197 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_link _ q36 _ _ q196 q35)
                           (Tropic.Mag.rootMark q6 q36)
                         have q198 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q196 q35 (Tropic.Mag.rootMark q6 q36)
                         have q200 := @Iff.mp _ (¬Tropic.Cmp q6 q36 q3 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have q201 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
                         have q203 := fun (q174 : Tropic.Cmp q6 q36 q16 q7) => have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q174 q178
                           (Tropic.Mag.rootMark q6 q36) :); have q180 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q175 _ q179) (@Tropic.checked q6 q26 _ 15 rfl rfl) :);
                           have q181 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) q180 :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q69) _ q181 :);
                           have q199 := (Tropic.Mag.plus _ _ _ _ q182 _ (Tropic.Mag.plus _ _ _ _ q197 _ q198) :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _
                           (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q200 q11 _ q199 q201 :); (Tropic.Mag.finish _ _ q202 :)
                         have q204 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) (Tropic.Step.cost_ub _ _ q203) q178 q127
                         have q205 := Tropic.Mag.plus _ _ _ _ q204 _ (@Tropic.Mag.marked q6 q26 _ q3 _ q37 (@Tropic.Mag.leftMark q6 _ q3 q18 (@Tropic.Mag.rootMark q6 _)))
                         have q216 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q195)
                         have q222 := fun (q1 : ¬Much (nGoal G) q2 1) => have q156 := (fun (q155 : ¬Grow (nGoal G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q155) :); have q157 := (@Iff.mp _ (Tropic.Cmp q6 q14 q7 q21) (@RTrop.grow G
                           (nGoal G) 1 q2) (Classical.byContradiction q156) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q21 15 rfl rfl) q157 q11
                           (Tropic.Mag.rootMark q6 q14) :); have q163 := (fun (q144 : Tropic.Promo q6 false q21 q25) => have q154 := (fun (q148 : ¬Tropic.Cmp q6 q36 q25 q22) => have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                           (Tropic.spot_intro q6 q26 18 q22 15 rfl rfl) q148 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q140 q149) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 18))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q25 _ (@Tropic.Lin.radd q6 q26 q25 _ (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q22 _
                           (Tropic.spot_intro q6 q26 18 q22 15 rfl rfl) _ _ q140 (@Tropic.Op.subRow q6 _ q22))) _ q151 :); (Tropic.Lin.finish q6 q26 true q25 false (Tropic.Pack.spot (Nat.pow 15 19))
                           (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) q152 0 (@Tropic.checked q6 q26 _ 15 rfl rfl)
                           (Tropic.Step.promo_sign _ _ _ _ q144) :) :); have q158 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q144) (Tropic.Step.cmp_link _ _ _ _ q157 q11) :); have q159 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q154) q158 :); have q161 := (Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.plus q6 q26 q14 _ (@Tropic.Mag.weak q6 q26 q14 q36 q21 _ (Tropic.spot_intro q6 q26 15 q21 15 rfl rfl) q25 _
                           (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q144) (Tropic.Step.cmp_link _ _ _ _ q157 q11) (@Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.weak q6 q26 q14 q36 q25 _
                           (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 18 q22 15 rfl rfl) (Classical.byContradiction q154) q158 (@Tropic.Mag.twoMark q6 q14))) :);
                           have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 18 q22 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q147 q159 _ q161 (@Tropic.checked q6 q26 _ 15 rfl rfl) :);
                           (Tropic.Mag.finish _ _ q162 :) :); have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 19 q25 15 rfl rfl) q163 :); have q169 := (fun (q166 : Tropic.Good q6 true true q21) =>
                           Tropic.Step.cmp_link _ _ _ _ q157 q11 (Tropic.Step.sign_zero _ _ q167 q166) :); have q171 := (fun (q137 : ¬Tropic.Promo q6 true q21 q23) => have q143 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) q137 :); have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q143 (Tropic.Pack.spot (Nat.pow 15 19)) q164 :);
                           (Tropic.Lin.finish q6 q26 true q21 true (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.spot_intro q6 q26 15 q21 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))) (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q165) 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) q169 :) :); have q172 := (Tropic.Step.promo_cmp _ _ _ _
                           (Classical.byContradiction q171) :); have q173 := (Tropic.Step.cmp_link _ q36 _ _ q172 (Tropic.Step.cmp_link _ _ _ _ q157 q11) :); have q212 := (fun (q52 : Tropic.Cmp q6 q36 q14 q3) =>
                           have q206 := (Tropic.Mag.plus _ _ _ _ q205 _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q3 _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q3) q35 q127) _
                           (@Tropic.Mag.weak q6 q26 _ q36 q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q52 (Tropic.Step.cmp_link _ q36 _ _ q196 q35) q127)) :);
                           have q207 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) _ q206 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); have q208 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q21 15 rfl rfl) q157 q11 q207 :); have q209 := (Tropic.Mag.plus _ _ _ _ q208 _ (@Tropic.Mag.weak q6 q26 _ q36 q21 _
                           (Tropic.spot_intro q6 q26 15 q21 15 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) q172 (Tropic.Step.cmp_link _ _ _ _ q157 q11) q127) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q26 14 q23 15 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 15 rfl rfl) q136 q173 _ q209 (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
                           (Tropic.Mag.joinOut _ _ _ _ q133 q210) :) :); have q213 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 5 q3 15 rfl rfl) q212 :); have q218 := (fun (q50 : ¬Tropic.Promo q6 false q14 q15) =>
                           have q214 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q50 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q213 (Tropic.Pack.spot
                           (Nat.pow 15 0)) q214 :); (Tropic.Lin.finish q6 q26 true q14 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                           (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q215) 0 (@Tropic.checked q6 q26 _ 15 rfl rfl) q216 :) :); have q219 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q218) :);
                           have q220 := (Tropic.Step.cmp_link _ q36 _ _ q219 (Tropic.Step.cmp_link _ q36 _ _ q196 q35) :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
                           (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q49 q220 _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.plus q6 q26 _ _ q111 _ (@Tropic.Mag.scaleLB q6 q26 _ q14 _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl))) _
                           (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q36 q16 _ (Tropic.spot_intro q6 q26 2 q16 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) (Tropic.Step.cost_ub _ _ q203) q178
                           (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q26 _ q36 q14 _ (Tropic.spot_intro q6 q26 3 q14 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q26 0 q15 15 rfl rfl) q219
                           (Tropic.Step.cmp_link _ q36 _ _ q196 q35) (Tropic.Mag.twoMark q6 (Scale.v G))))) (@Tropic.checked q6 q26 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q221 :)
                         exact Classical.byContradiction q222)
  · intro u; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              let q2 := Ray.energy (X e u plus)
              let q3 := Scale.v locPrice
              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
              let q7 := Tropic.Step.one q6
              have q8 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509000000 rfl
              have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 100) (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
              let q10 := Scale.v polish
              have q11 := Tropic.Step.cmp_link q6 q10 (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
              have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
              have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
              let q14 := Scale.R.val (Scale.res G q3)
              let q15 := q3 - q14
              let q16 := Tropic.Step.cost q6 q14
              have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q18 := Tropic.Step.cost q6 q10
              let q19 := Scale.R.val (Scale.res G q10)
              let q20 := Scale.R.val q2
              let q21 := Ray.energy (X d u plus)
              let q22 := Scale.R.val q21
              let q23 := q20 - q22
              let q24 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q20
              let q25 := q10 - q19
              let q26 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q16) (Tropic.fork q6 3 (fun h => q14) fun h =>
                                                 Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q3) fun h => Q 509000000) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Q 509000000)) (Tropic.fork q6 8 (fun h => 2) fun h =>
                                                 Tropic.Op.sub q6 2 q3)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 12 (fun h => q19) (Tropic.fork q6 13
                (fun h => q10) fun h => q23))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q22) (Tropic.fork q6 16 (fun h => q20) fun h => q24)) (Tropic.fork q6 18 (fun h => Tropic.Step.zero q6) (Tropic.fork q6 19 (fun h => q25)
                fun h => Tropic.Op.sub q6 2 q10)))) }
              have q27 := Tropic.spot_intro q6 q26 4 (Q 510000000) 11 rfl rfl
              have q28 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) (Q 100))
              have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
              have q30 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q29
              have q31 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
              have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ q27 q13 q11 _ q30 q31
              have q34 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 8 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 9 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 8 _ 11 rfl rfl)
                (@Tropic.Op.subRow q6 _ q3)))
              have q36 := Tropic.spot_intro q6 q26 9 (Tropic.Op.sub q6 2 q3) 11 rfl rfl
              have q37 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q3)) (Tropic.Op.leSub q6 2 q3) (Scale.two_le (QS 100))
              have q40 := fun (q33 : ¬Tropic.Promo q6 true q7 q3) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) q33 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 5))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q36 q37) :);
                (Tropic.Lin.finish q6 q26 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 1
                   (@Tropic.checked q6 q26 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
              let q42 := Tropic.Step.two q6
              have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q42 _ _ q41 q11)
                (@Tropic.Mag.rightMark q6 _ _ _ q28)
              have q45 := Tropic.spot_intro q6 q26 6 (Q 509000000) 11 rfl rfl
              have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl))) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.marked q6 q26 _ _ _
                (@Tropic.spot_intro q6 q26 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ (@Tropic.Mag.weak q6 q26 _ q42 _ _ q45 _ _ (@Tropic.spot_intro q6 q26 7 _ 11 rfl rfl)
                (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q6 _)))
              have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ q45 q9 q11 _ q46 (@Tropic.checked q6 q26 _ 11 rfl rfl)
              have q49 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) q4 q11 _ q43
                (@Tropic.checked q6 q26 _ 11 rfl rfl) :); have q48 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
              have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q49)
              have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q50
              have q53 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q15 _ (@Tropic.spot_intro q6 q26 0 q15 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 11 rfl rfl) q3 _
                (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) (@Tropic.Op.subRow q6 q3 q14)))
              have q59 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G))
              have q60 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q59)
              have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ q27 q13 q11 _ q60 q31
              have q63 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl)
              have q64 := Tropic.Mag.ofUnit _ _ (Q 100) _ (Tropic.Mag.negUnit _ _ _ q63)
              have q67 := fun (q65 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q65)
              have q72 := fun (q62 : Tropic.Cmp q6 q42 q18 q7) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 10 q18 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) q62 q67 (Tropic.Mag.twoMark q6
                (Q 100)) :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 10 q18 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q64 _ q68) (@Tropic.checked q6 q26 _ 11 rfl rfl) :);
                have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q69 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ q45 q9 q11 _ q70 (@Tropic.checked q6 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :)
              have q73 := Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.cost_ub _ _ q72) q67
              have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q73 (@Tropic.Mag.leftMark q6 _ _ _ q59)
              have q77 := fun (q58 : ¬Tropic.Cmp q6 (Scale.v G) q10 q7) => have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) q58 q11 _ q74
                (@Tropic.checked q6 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q75) :)
              have q78 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q77)
              have q79 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q25) (@Iff.refl _) q78
              have q81 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q63)
              have q82 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q26 10 q18 11 rfl rfl)
              have q85 := fun (q57 : Tropic.Promo q6 true q10 q25) => have q80 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q57) q73 :); have q83 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q82) _
                (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q42 q18 _ (Tropic.spot_intro q6 q26 10 q18 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q72) q67
                (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q26 _ q42 q10 _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) q25 _ (Tropic.spot_intro q6 q26 19 q25 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q57) q73
                (@Tropic.Mag.twoMark q6 _))) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 19 q25 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) q79 q80 _ q83
                (@Tropic.checked q6 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :)
              have q86 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 19 q25 11 rfl rfl) q85
              have q90 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.rscale q6 q26 _ _ (@Tropic.spot_intro q6 q26 8 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) 1 2
                (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 20 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 8 _ 11 rfl rfl)
                (@Tropic.Op.subRow q6 _ q10)))
              have q92 := Tropic.spot_intro q6 q26 20 (Tropic.Op.sub q6 2 q10) 11 rfl rfl
              have q93 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q10)) (Tropic.Op.leSub q6 2 q10) (Scale.two_le (QS 509000000))
              have q96 := fun (q89 : ¬Tropic.Promo q6 true q7 q10) => have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) q89 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 11 13))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 20))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q92 q93) :);
                (Tropic.Lin.finish q6 q26 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 20)) (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 20))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q94) 1
                   (@Tropic.checked q6 q26 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
              have q97 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q96)
              have q99 := fun (q55 : ¬Tropic.Promo q6 true q10 q19) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 12 q19 11 rfl rfl) q55 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 11 12))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q10 _ (@Tropic.Lin.radd q6 q26 q25 _
                (@Tropic.spot_intro q6 q26 19 q25 11 rfl rfl) q19 _ (Tropic.spot_intro q6 q26 12 q19 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) (@Tropic.Op.subRow q6 q10 q19))) _ q87 :);
                (Tropic.Lin.finish q6 q26 true q10 true (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 19))
                   (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 11 19))))) q88 0 (@Tropic.checked q6 q26 _ 11 rfl rfl) q97 :)
              have q100 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99)
              have q101 := Tropic.spot_intro q6 q26 11 (Tropic.Step.cost q6 q19) 11 rfl rfl
              have q102 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Q 100) q19)
              have q103 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q6 q26 12 q19 11 rfl rfl) _ _ q101 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_link _ q42 _ _ q100 q73) q102
              have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q19 _ (@Tropic.spot_intro q6 q26 11 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q19 (@Tropic.Mag.rootMark q6 _))) _ q103
              have q105 := Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q42 q18 _ (Tropic.spot_intro q6 q26 10 q18 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl)
                (Tropic.Step.cost_ub _ _ q72) q67 q102) _ (@Tropic.Mag.weak q6 q26 _ q42 q10 _ (Tropic.spot_intro q6 q26 13 q10 11 rfl rfl) q19 _ (Tropic.spot_intro q6 q26 12 q19 11 rfl rfl) q100 q73 q102))
              have q106 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 10 q18 11 rfl rfl) _ q105 (@Tropic.checked q6 q26 _ 11 rfl rfl)
              have q107 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q106
              have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ q45 q9 q11 _ q107 (@Tropic.checked q6 q26 _ 11 rfl rfl)
              have q111 := fun (q109 : Tropic.Cmp q6 q19 q7 q23) => Iff.mp (@Iff.refl _) (px u) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q109)
              have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q23 _ (Tropic.spot_intro q6 q26 14 q23 11 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) q20 _
                (@Tropic.spot_intro q6 q26 16 q20 11 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q24 _ (@Tropic.spot_intro q6 q26 17 q24 11 rfl rfl) q20 _
                (@Tropic.spot_intro q6 q26 16 q20 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 18 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q20)))
              have q114 := Tropic.spot_intro q6 q26 18 (Tropic.Step.zero q6) 11 rfl rfl
              have q115 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
              have q116 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q113) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q114 q115)
              have q125 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
              have q133 := fun (q131 : ¬Grow (price G) 1 q21) => @Iff.mp _ (¬¬Grow (price G) 1 q21) (@Iff.refl _) (@low _ qi1 _ _ _ _ h u) (@Iff.mpr _ _ (@Iff.refl _) q131)
              have q134 := @Iff.mp _ (Tropic.Cmp q6 q14 q7 q22) (@RTrop.grow G (price G) 1 q21) (Classical.byContradiction q133)
              have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) q134 q11 (Tropic.Mag.rootMark q6 q14)
              have q144 := @Iff.mp _ (Tropic.Good q6 true false q22) (@RTrop.le G 0 q21) (@Ray.energy_nonneg G κ C E (X d u plus))
              have q146 := fun (q143 : Tropic.Good q6 true true q22) => Tropic.Step.cmp_link _ _ _ _ q134 q11 (Tropic.Step.sign_zero _ _ q144 q143)
              have q152 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q63)
              have q155 := fun (q153 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q153)
              have q178 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q26 2 q16 11 rfl rfl)
              have q181 := fun (q1 : ¬¬Much (price G) q2 1) => have q121 := (fun (q120 : ¬¬Grow (price G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q120) :); have q123 := (fun (q119 : Tropic.Cmp q6 q14 q7 q20) => Iff.mp (@Iff.refl _)
                (Classical.byContradiction q121) (@Iff.mpr _ _ (@RTrop.grow G _ _ q2) q119) :); have q140 := (fun (q118 : Tropic.Promo q6 false q22 q24) => have q130 := (fun (q124 : ¬Tropic.Cmp q6 q42 q24 q20) =>
                have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 16 q20 11 rfl rfl) q124 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 18))
                (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q114 q125) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q24 _ (@Tropic.Lin.radd q6 q26 q24 _
                (Tropic.spot_intro q6 q26 17 q24 11 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 16 q20 11 rfl rfl) _ _ q114 (@Tropic.Op.subRow q6 _ q20))) _ q127 :); (Tropic.Lin.finish q6 q26 true q24 false (Tropic.Pack.spot (Nat.pow 11 17))
                (Tropic.spot_intro q6 q26 17 q24 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Pack.spot (Nat.pow 11 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18))))
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))))) q128 0 (@Tropic.checked q6 q26 _ 11 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q118) :) :);
                have q135 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q118) (Tropic.Step.cmp_link _ _ _ _ q134 q11) :); have q136 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) q135 :);
                have q138 := (Tropic.Mag.plus _ _ _ _ q137 _ (@Tropic.Mag.plus q6 q26 q14 _ (@Tropic.Mag.weak q6 q26 q14 q42 q22 _ (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) q24 _ (Tropic.spot_intro q6 q26 17 q24 11 rfl rfl)
                (Tropic.Step.promo_cmp _ _ _ _ q118) (Tropic.Step.cmp_link _ _ _ _ q134 q11) (@Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.weak q6 q26 q14 q42 q24 _ (Tropic.spot_intro q6 q26 17 q24 11 rfl rfl) q20 _
                (Tropic.spot_intro q6 q26 16 q20 11 rfl rfl) (Classical.byContradiction q130) q135 (@Tropic.Mag.twoMark q6 q14))) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 16 q20 11 rfl rfl) _ _
                (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) q123 q136 _ q138 (@Tropic.checked q6 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                (Tropic.spot_intro q6 q26 17 q24 11 rfl rfl) q140 :); have q148 := (fun (q112 : ¬Tropic.Promo q6 false q22 q23) => have q117 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 14 q23 11 rfl rfl) q112 :);
                have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 14)) q117 (Tropic.Pack.spot (Nat.pow 11 17)) q141 :); (Tropic.Lin.finish q6 q26 true q22 true (Tropic.Pack.spot (Nat.pow 11 15))
                (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 15)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Pack.spot (Nat.pow 11 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 17)))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q142) 0
                (@Tropic.checked q6 q26 _ 11 rfl rfl) q146 :) :); have q149 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q148) :); have q150 := (Tropic.Step.cmp_link _ q42 _ _ q149 (Tropic.Step.cmp_link _ _ _ _ q134 q11) :);
                have q159 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 14 q23 11 rfl rfl) q149 (Tropic.Step.cmp_link _ _ _ _ q134 q11) (Tropic.Mag.twoMark q6 q19) :);
                have q161 := (fun (q151 : Tropic.Cmp q6 q42 q16 q7) => have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) q151 q155
                (Tropic.Mag.twoMark q6 q19) :); have q157 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q152 _ q156) (@Tropic.checked q6 q26 _ 11 rfl rfl) :);
                have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) q134 q11 q157 :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q6 q26 14 q23 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) q111 q150 _ (Tropic.Mag.plus _ _ _ _ q158 _ q159) (@Tropic.checked q6 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q160 :) :);
                have q162 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q6 q26 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q14 11 rfl rfl) (Tropic.Step.cost_ub _ _ q161) q155 q102 :); have q163 := (Tropic.Mag.plus _ _ _ _
                (@Tropic.Mag.ofUnit q6 q26 _ _ (Tropic.Mag.negUnit _ _ _ q63)) _ q162 :); have q170 := (fun (q54 : Tropic.Cmp q6 q42 q14 q3) => have q164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q26 _ _ q3 _
                (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q42 _ _ q41 q11) (@Tropic.Mag.leftMark q6 _ _ q19 (@Tropic.Mag.rootMark q6 _))) _
                (@Tropic.Mag.weak q6 q26 _ q42 q14 _ (Tropic.spot_intro q6 q26 3 q14 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) q54 (@Tropic.Step.cmp_link q6 q42 q16 q14 (Tropic.Step.cost_ub _ _ q161) q155) q102) :);
                have q165 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q163 _ q164) (@Tropic.checked q6 q26 _ 11 rfl rfl) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _
                (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) q134 q11 q165 :); have q167 := (Tropic.Mag.plus _ _ _ _ q166 _ (@Tropic.Mag.weak q6 q26 _ q42 q22 _
                (Tropic.spot_intro q6 q26 15 q22 11 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 14 q23 11 rfl rfl) q149 (Tropic.Step.cmp_link _ _ _ _ q134 q11) q102) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q6 q26 14 q23 11 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 11 rfl rfl) q111 q150 _ q167 (@Tropic.checked q6 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q168) :) :);
                have q171 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q26 5 q3 11 rfl rfl) q170 :); have q174 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.cost_ub _ _ q161) q155 :); have q176 := (fun
                (q52 : ¬Tropic.Cmp q6 q42 q14 q15) => have q172 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q26 0 q15 11 rfl rfl) q52 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 5))) q171 (Tropic.Pack.spot (Nat.pow 11 0)) q172 :); (Tropic.Lin.finish q6 q26 false q14 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q26 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q173) 0 (@Tropic.checked q6 q26 _ 11 rfl rfl) q174 :) :); have q177 := (Tropic.Step.cmp_link _ _ _ _
                (Classical.byContradiction q176) q174 :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q178) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q42 q16 _
                (Tropic.spot_intro q6 q26 2 q16 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 3 q14 11 rfl rfl) (Tropic.Step.cost_ub _ _ q161) q155 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q26 _ q42 q14 _
                (Tropic.spot_intro q6 q26 3 q14 11 rfl rfl) q15 _ (Tropic.spot_intro q6 q26 0 q15 11 rfl rfl) (Classical.byContradiction q176) q174 (@Tropic.Mag.twoMark q6 _))) :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q51 q177 _ q179 (@Tropic.checked q6 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q180 :)
              exact Classical.byContradiction q181)
  · intro u; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
              let q5 := Scale.R.val (Scale.res G (Scale.v locPrice))
              let q6 := Scale.R.val (Ray.energy (X e u plus))
              let q7 := Tropic.Step.one q4
              have q9 := @Nat.le_of_ble_eq_true (Nat.succ 100) 509000000 rfl
              have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 100) (Q 509000000) q7) (@Iff.refl _) (Q_gap q9)
              have q11 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
              let q13 := Scale.R.val (Ray.energy (X d u plus))
              let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q13
              let q15 := q6 - q13
              let q16 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q13)) (Tropic.fork q4 3 (fun h => q14) (Tropic.fork q4 4 (fun h =>
                Tropic.Step.zero q4) fun h => q15)) }
              have q17 := Tropic.spot_intro q4 q16 4 (Tropic.Step.zero q4) 11 rfl rfl
              have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) _ _ q17 (Tropic.Op.subRow q4 (Tropic.Step.zero q4) q13)
              have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
              have q24 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 5 q15 11 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) q6 _
                (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (@Tropic.Op.subRow q4 q6 q13)) _ (@Tropic.Lin.rzNeg q4 q16 _ q18))
              have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
              have q26 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 q25)
              have q30 := fun (q28 : Tropic.Cmp q4 (Scale.R.val (Scale.res G (Scale.v polish))) q7 q15) => Iff.mp (@Iff.refl _) (px u) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q28)
              have q40 := @Iff.mp _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 (Ray.energy (X e u plus))) (@Ray.energy_nonneg G κ C D (X e u plus))
              have q51 := @RTrop.grow G (price G) (Ray.energy (X d u plus)) 1
              have q52 := @Iff.mp _ (Tropic.Cmp q4 q5 q13 q7) q51 (@high _ qi1 _ _ _ _ h u)
              have q56 := fun (q1 : ¬Ray.Mild (price G) (X e u plus)) => have q8 := (fun (q2 : Tropic.Cmp q4 q5 q6 q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q2) :); have q35 := (fun (q27 : Tropic.Promo q4 true q6 q15) =>
                have q31 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ (Tropic.Step.promo_cmp _ _ _ _ q27) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q32 := (Tropic.Mag.strong _ _ q5 _ _ _ (Tropic.spot_intro q4 q16 5 q15 11 rfl rfl) _ _
                (Tropic.spot_intro q4 q16 0 q7 11 rfl rfl) q30 q31 :); have q33 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q15 11 rfl rfl)
                (Tropic.Step.promo_cmp _ _ _ _ q27) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 q5) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q7 11 rfl rfl) _ _
                (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) (@Tropic.checked q4 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                (Tropic.spot_intro q4 q16 5 q15 11 rfl rfl) q35 :); have q42 := (fun (q39 : Tropic.Good q4 true true q6) => Tropic.Step.cmp_z _ _ _ _ q8 (Tropic.Step.sign_zero _ _ q40 q39) :); have q44 := (fun
                (q23 : ¬Tropic.Promo q4 false q6 q14) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q23 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 5))) q36 (Tropic.Pack.spot (Nat.pow 11 3)) q37 :); (Tropic.Lin.finish q4 q16 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q38) 0 (@Tropic.checked q4 q16 _ 11 rfl rfl) q42 :) :); have q45 := (Tropic.Step.promo_sign _ _ _ _
                (Classical.byContradiction q44) :); have q47 := (fun (q12 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q14 q13) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) q12 :);
                have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                (Tropic.Lin.ofZero _ _ true q14 _ q18) _ q21 :); (Tropic.Lin.finish q4 q16 true q14 false (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 2))))) q22 0 (@Tropic.checked q4 q16 _ 11 rfl rfl) q45 :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44) :); have q49 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q48
                (Tropic.Step.cmp_z _ _ _ _ q8) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q49 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) _ _
                (Tropic.spot_intro q4 q16 0 q7 11 rfl rfl) q52 q50 (Tropic.Mag.rootMark q4 q5) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q4 q16 q5 _ (@Tropic.Mag.weak q4 q16 q5 _ q6 _
                (Tropic.spot_intro q4 q16 1 q6 11 rfl rfl) q14 _ (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q16 q5 _ q14 _
                (Tropic.spot_intro q4 q16 3 q14 11 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 2 q13 11 rfl rfl) (Classical.byContradiction q47) q49 (Tropic.Mag.twoMark q4 q5))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q8 q11 _ q54 (@Tropic.checked q4 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :)
              exact Classical.byContradiction q56)
  · intro r
    have s := h.short r
    rw [Ray.near_zero,Gain.energy] at s ⊢
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := cash pool G ^ 2
     let q3 := q2 * Ray.energy (Y e r plus)
     have q4 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Q 506000000
     let q8 := Q 509000000
     let q9 := Tropic.Step.one q6
     have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (Q_gap q4)
     let q11 := Scale.v polish
     have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q8 (Q 510000000) q9) (@Iff.refl _) (Q_gap q13)
     let q15 := Q 505000000
     let q16 := Scale.R.val (Scale.res G q15)
     let q17 := q15 - q16
     let q18 := Tropic.Step.cost q6 q16
     let q19 := Tropic.Step.cost q6 q11
     let q20 := Scale.R.val (Scale.res G q11)
     let q21 := Scale.R.val (Ray.energy (Y e r plus))
     let q22 := Scale.R.val (Ray.energy (Y d r plus))
     let q23 := q21 - q22
     let q24 := pool.val
     let q25 := Scale.R.val (Scale.res G q24)
     let q26 := Scale.R.val (cash pool G) ^ 2
     let q27 := Scale.R.val q2 * q21
     let q28 := Tropic.Op.mul q6 q26 q23
     let q29 := q11 - q20
     let q30 := Scale.R.val q2 * q22
     let q31 := q24 - q25
     let q32 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => Q 510000000) fun h => q17)) (Tropic.fork q6 3 (fun h => q18)
                                        (Tropic.fork q6 4 (fun h => q16) fun h => q7))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 7 (fun h => q8) fun h => Tropic.Step.cost q6 q8))
                                        (Tropic.fork q6 9 (fun h => q15) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q15) fun h => q19)))) (Tropic.fork q6 17 (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q20)
       (Tropic.fork q6 13 (fun h => q20) fun h => q11)) (Tropic.fork q6 15 (fun h => q23) (Tropic.fork q6 16 (fun h => q25) fun h => q26))) (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h => q27) (Tropic.fork q6 19 (fun h => q24) fun h =>
       q28)) (Tropic.fork q6 21 (fun h => q29) (Tropic.fork q6 22 (fun h => q30) fun h => q31)))) }
     have q33 := Tropic.spot_intro q6 q32 1 (Q 510000000) 23 rfl rfl
     let q34 := Tropic.Step.two q6
     let q35 := Tropic.Mag.join q6 q34 (Scale.v G)
     have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q35)
     have q37 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q36
     have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q34 (Q 510000000) q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q39 := Tropic.checked q6 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 1))))) 23 rfl rfl
     have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ q33 q38 q12 _ q37 q39
     let q42 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q34 q15) q7) q8) (Scale.v G)
     have q43 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q42)
     have q44 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q43
     have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ q33 q38 q12 _ q44 q39
     have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl)
     have q47 := Tropic.spot_intro q6 q32 6 (Tropic.Step.cost q6 q7) 23 rfl rfl
     have q48 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q42 _ q8 (@Tropic.Mag.leftMark q6 q42 _ _ (Tropic.Mag.rootMark q6 q42)))
     have q49 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
     have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q7 q9) (@Iff.refl _) (Q_gap q49)
     have q51 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q42 _ q7 (@Tropic.Mag.leftMark q6 q42 _ q8 (@Tropic.Mag.leftMark q6 q42 _ _ (Tropic.Mag.rootMark q6 q42))))
     have q52 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 5 q7 23 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q50) q51
     have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q47 q48) _ q52
     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q46) _ q53
     have q55 := Tropic.checked q6 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) 23 rfl rfl
     have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 5 q7 23 rfl rfl) q50 q12 _ q54 q55
     have q57 := Tropic.spot_intro q6 q32 8 (Tropic.Step.cost q6 q8) 23 rfl rfl
     have q58 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q42 _ _ (Tropic.Mag.rootMark q6 q42))
     have q59 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 7 q8 23 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q6 q8) (Tropic.Step.cmp_z _ _ _ _ q10) q51
     have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q57 q58) _ q59
     have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q46) _ q60
     have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q8 23 rfl rfl) q10 q12 _ q61 (@Tropic.checked q6 q32 _ 23 rfl rfl)
     have q63 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q56) q62
     have q64 := Tropic.Mag.joinOut _ _ _ _ q63 (@Tropic.Mag.forceOut q6 q32 q42 q8 q9 _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ q33 q14 q12 _ q44 q39)
     have q65 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q42 _ q7 (@Tropic.Mag.leftMark q6 q42 _ q8 (@Tropic.Mag.leftMark q6 q42 _ _ (Tropic.Mag.rootMark q6 q42))))
     have q66 := Tropic.spot_intro q6 q32 10 (Tropic.Step.cost q6 q15) 23 rfl rfl
     have q69 := fun (q67 : Tropic.Good q6 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q15 true q67)
     have q70 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) _ _ q66 (Tropic.Step.cost_lb q6 q15) q69 q51
     have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q66 q65) _ q70
     have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q46) _ q71
     have q75 := fun (q41 : ¬Tropic.Cmp q6 (Scale.v G) q15 q9) => have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) q41 q12 _ q72
       (@Tropic.checked q6 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q73) :)
     have q76 := Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q75)
     have q77 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q17) (@Iff.refl _) q76
     have q82 := Tropic.Mag.strong _ _ q35 _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
     have q83 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q35)
     have q87 := fun (q80 : Tropic.Promo q6 true q15 q17) => have q81 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) q69 :); have q84 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q32 2 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q69 q83 :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 2 q17 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q77 q81 _ (Tropic.Mag.plus _ _ _ _ q82 _ q84) (@Tropic.checked q6 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q85) :)
     let q88 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q90 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q91 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q90
     have q92 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q91
     have q93 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q89 q92
     have q94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q15 q16) (Tropic.X.NF.atom q6 q15) (Tropic.X.NF.atom q6 q16) q93
     let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q88
     let q96 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q91 q95
     have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q98 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q99 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q97 q89 q98
     have q100 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q15 true q17 q96 q94 q87) q99
     have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q103 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q90
     have q104 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q103
     have q105 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q89 q104
     have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q110 := fun (q79 : ¬Tropic.Promo q6 true q15 q16) => have q102 := (Tropic.X.D.lack q6 q15 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q88) (Tropic.X.NF.atom q6 q16) q79 :);
       have q106 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q102 q101) q100 q105 :); have q108 := (Tropic.X.D.doneNeg _ _ _ _ _ q106 (Tropic.X.NF.atom q6 q15) q107 :);
       (@Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q15) (@And.left _ _ (@Q_large _)) q108 :)
     have q113 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q34 q8) (Scale.v G))
     have q114 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q113)
     have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ q33 q38 q12 _ q114 q39
     have q116 := Tropic.Mag.joinOut _ _ _ _ q115 (@Tropic.Mag.forceOut q6 q32 _ q8 q9 _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ q33 q14 q12 _ q114 q39)
     have q117 := _root_.OAI.NumberTheory.RankCircuits.XTR.Player.Gain.cost pool
     have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q32 _ q7 _ q47 (@Tropic.Mag.rightMark q6 _ q15 q7 (@Tropic.Mag.rootMark q6 _))) _ (@Tropic.Mag.weak q6 q32 _ q34 q7 _ (Tropic.spot_intro q6 q32 5 q7 23 rfl rfl) _ _ q47
       (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.twoMark q6 _))
     have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q32 _ _ q46) _ q119
     have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 5 q7 23 rfl rfl) q50 q12 _ q120 q55
     have q124 := fun (q122 : Tropic.Good q6 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q122)
     let q125 := Tropic.Mag.join q6 q15 q7
     have q132 := fun (q118 : Tropic.Cmp q6 q34 q19 q9) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q118 q124 (Tropic.Mag.twoMark q6 q125) :);
       have q127 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q32 _ _ (@Tropic.Mag.negUnit q6 q32 _ q46)) _ q126 :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) _ q127
       (@Tropic.checked q6 q32 _ 23 rfl rfl) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (@And.right _ _ (@QS_cmp _))
       (Tropic.Step.cmp_z _ _ _ _ q10) q128 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q8 23 rfl rfl) q10 q12 _ q129 (@Tropic.checked q6 q32 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q130) :)
     have q133 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q113)
     have q134 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl) (Tropic.Step.cost_ub _ _ q132) q124 q133
     have q135 := Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.weak q6 q32 _ q8 q11 _ (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (@And.left _ _ (@QS_cmp _))
       (@Tropic.Step.cmp_link q6 q34 q19 q11 (Tropic.Step.cost_ub _ _ q132) q124) (@Tropic.Mag.rightMark q6 _ q34 q8 (@Tropic.Mag.leftMark q6 _ _ _ q113)))
     have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q32 _ _ (@Tropic.Mag.negUnit q6 q32 _ q46)) _ q135
     have q137 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) _ q136 (@Tropic.checked q6 q32 _ 23 rfl rfl)
     have q141 := fun (q112 : ¬Tropic.Cmp q6 (Scale.v G) q24 q9) => have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 19 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (And.right q117)
       (Tropic.Step.cmp_z _ _ _ _ q112) q137 :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 19 q24 23 rfl rfl) q112 q12 _ q138
       (@Tropic.checked q6 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q139) :)
     have q142 := Tropic.Op.impApp _ _ (@Scale.res_approx G q24) (Classical.byContradiction q141)
     have q143 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q31) (@Iff.refl _) q142
     have q149 := Tropic.Mag.marked _ _ _ _ _ q47 (@Tropic.Mag.rightMark q6 _ q15 q7 (@Tropic.Mag.leftMark q6 _ q125 q20 (@Tropic.Mag.rootMark q6 _)))
     have q150 := Tropic.Mag.plus _ _ _ _ q149 _ (@Tropic.Mag.weak q6 q32 _ q34 q7 _ (Tropic.spot_intro q6 q32 5 q7 23 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.twoMark q6 _))
     have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q32 _ _ q46) _ q150
     have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 5 q7 23 rfl rfl) q50 q12 _ q151 q55
     have q156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q32 _ _ q46) _ (@Tropic.Mag.plus q6 q32 _ _ (@Tropic.Mag.marked q6 q32 _ q11 _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) q137) _ (@Tropic.Mag.weak q6 q32 _ q34 q11 _
       (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl) q19 _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) (@Tropic.Step.cost_lb q6 q11) (@Tropic.Step.cmp_link q6 q34 q19 q11 (Tropic.Step.cost_ub _ _ q132) q124) q133))
     have q159 := fun (q155 : ¬Tropic.Cmp q6 (Scale.v G) q11 q9) => have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl) q155 q12 _ q156
       (@Tropic.checked q6 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q157) :)
     have q160 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q159)
     have q161 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q29) (@Iff.refl _) q160
     have q162 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q132) q124
     have q163 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q46)
     have q164 := Tropic.Mag.scaleLB _ _ q35 _ _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl)
     have q168 := fun (q154 : Tropic.Cmp q6 q34 q11 q29) => have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q163 _ q164) _ (@Tropic.Mag.plus q6 q32 q35 _ (@Tropic.Mag.weak q6 q32 q35 q34 q19 _
       (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) q11 _ (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl) (Tropic.Step.cost_ub _ _ q132) q124 q83) _ (@Tropic.Mag.weak q6 q32 q35 q34 q11 _ (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl) q29 _
       (Tropic.spot_intro q6 q32 21 q29 23 rfl rfl) q154 q162 q83)) :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 21 q29 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q161
       (Tropic.Step.cmp_link _ _ _ _ q154 q162) _ q165 (@Tropic.checked q6 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q166) :)
     let q169 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q171 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q172 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q171
     have q173 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q170 q172
     have q174 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q20) (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 q20) q173
     let q175 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q169
     have q176 := Tropic.X.D.small q6 false q11 false q29 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q175 q171) q174 q168
     let q177 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q169
     have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q180 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q175 q171 q177 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q171 q179 q172
     have q183 := fun (q153 : ¬Tropic.Cmp q6 q34 q11 q20) => have q178 := (Tropic.X.D.small q6 false q11 false q20 q177 (Tropic.X.NF.atom q6 q20) q153 :); have q181 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q178 q176 q180)
       (Tropic.X.NF.atom q6 q11) :); (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q132) q124 q181 :)
     have q184 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q162
     have q185 := Tropic.spot_intro q6 q32 12 (Tropic.Step.cost q6 q20) 23 rfl rfl
     let q186 := Tropic.Mag.join q6 q125 q20
     have q187 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 13 q20 23 rfl rfl) _ _ q185 (Tropic.Step.cost_lb q6 q20) q184 (Tropic.Mag.twoMark q6 q186)
     have q188 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q32 _ q20 _ (@Tropic.spot_intro q6 q32 12 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ q125 q20 (@Tropic.Mag.rootMark q6 _))) _ q187
     have q189 := Tropic.Mag.plus _ _ _ _ q188 _ (@Tropic.Mag.plus q6 q32 q186 _ (@Tropic.Mag.weak q6 q32 q186 q34 q19 _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) q11 _ (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl)
       (Tropic.Step.cost_ub _ _ q132) q124 (Tropic.Mag.twoMark q6 q186)) _ (@Tropic.Mag.weak q6 q32 q186 q34 q11 _ (Tropic.spot_intro q6 q32 14 q11 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q32 13 q20 23 rfl rfl)
       (Classical.byContradiction q183) q162 (Tropic.Mag.twoMark q6 q186)))
     have q190 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q32 11 q19 23 rfl rfl) _ q189 (@Tropic.checked q6 q32 _ 23 rfl rfl)
     have q191 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 7 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q190
     have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 7 q8 23 rfl rfl) q10 q12 _ q191 (@Tropic.checked q6 q32 _ 23 rfl rfl)
     have q195 := fun (q193 : Tropic.Cmp q6 q20 q9 q23) => Iff.mp (@Iff.refl _) (py r) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q193)
     have q198 := Tropic.Step.square q6 q25 q26 (Tropic.Op.powTwo q6 q25)
     have q199 := Tropic.Step.prod_sign q6 q26 q21 q27 rfl false false q198 (@Iff.mp _ _ (@RTrop.le G _ _) (@Ray.energy_nonneg G κ C D _))
     have q200 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q201 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q25 _ _ _ 1 1 q200
     have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
     let q203 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q204 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q203
     let q205 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q206 := Tropic.X.NF.mul q6 q25 q25 q26 q204 q204 q205 (Tropic.Op.powTwo q6 q25) (Tropic.X.NF.atom q6 q25) (Tropic.X.NF.atom q6 q25) q202
     let q207 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q208 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q207
     have q209 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q25 _ _ _ 2 q208
     have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 (@Eq.refl Bool true)
     let q211 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 2 q207
     let q212 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q211
     have q213 := Tropic.X.NF.mul q6 q26 q22 q30 q205 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q207) q212 (@Eq.refl (Hy ℝ) q30) q206 (Tropic.X.NF.atom q6 q22) q210
     have q217 := fun (q215 : Tropic.Cmp q6 q16 q9 q30) => Iff.mp (@Iff.refl _) s (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q215)
     have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q223 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q209 rfl
     let q224 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q225 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q224
     have q226 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q25 _ _ _ 2 q225
     have q227 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 (@Eq.refl Bool true)
     let q228 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q211
     let q229 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 2 q224
     let q230 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q229
     have q231 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q228 q230
     have q232 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q223 q227 q231
     have q233 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q234 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q224
     have q235 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q234
     have q236 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q233 q235
     have q237 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q21 q22) (Tropic.X.NF.atom q6 q21) (Tropic.X.NF.atom q6 q22) q236
     have q238 := Tropic.X.NF.mul _ q26 q23 q28 _ _ _ (@Eq.refl (Hy ℝ) q28) q206 q237 q232
     have q239 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q211 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q240 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q241 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q229
     have q242 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q228 q230 q212 q241 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q239 q240 q98
     have q244 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q241
     have q245 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q212 q241 q228 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q241 q239 q244
     have q247 := Tropic.X.NF.mul q6 q26 q21 q27 q205 q234 q230 rfl q206 (Tropic.X.NF.atom q6 q21) q227
     have q248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q255 := Tropic.Mag.ofUnit _ _ q186 _ (Tropic.Mag.negUnit _ _ _ q46)
     have q261 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q46)
     have q264 := fun (q262 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q262)
     have q269 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110)
     have q270 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_link _ q34 _ _ q269 q69) (Tropic.Mag.rootMark q6 q34)
     have q271 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl) q269 q69 (Tropic.Mag.rootMark q6 q34)
     have q273 := @Iff.mp _ (¬Tropic.Cmp q6 q34 q15 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q274 := Tropic.checked q6 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) 23 rfl rfl
     have q276 := fun (q260 : Tropic.Cmp q6 q34 q18 q9) => have q265 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q260 q264 (Tropic.Mag.rootMark q6 q34) :);
       have q266 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q261 _ q265) (@Tropic.checked q6 q32 _ 23 rfl (@Eq.refl Bool true)) :);
       have q267 := (Tropic.Mag.marked q6 q32 q34 q16 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) q266 :); have q268 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q46) _ q267 :);
       have q272 := (Tropic.Mag.plus _ _ _ _ q268 _ (Tropic.Mag.plus _ _ _ _ q270 _ q271) :); have q275 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) q273 q12 _ q272 q274 :); (Tropic.Mag.finish _ _ q275 :)
     have q277 := Tropic.Mag.weak q6 q32 q186 q34 q18 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl)
       (Tropic.Step.cost_ub _ _ q276) q264 (Tropic.Mag.twoMark q6 q186)
     have q278 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q186)
     have q279 := Tropic.Mag.marked _ _ _ _ _ q66 (Tropic.Mag.leftMark _ _ _ _ q278)
     let q295 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q297 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q298 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q295
     let q299 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q203
     have q300 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q295 q299 q204 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q295 q297 q298
     have q301 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q24 q25) (Tropic.X.NF.atom q6 q24) (Tropic.X.NF.atom q6 q25) q300
     have q303 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q304 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q303 q297 q98
     have q305 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q204
     have q306 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q303 q305
     have q324 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q95
     have q325 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q91 q95 q103 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q95 q107 q324
     have q334 := fun (q1 : ¬Much (jGoal G) q3 1) => have q146 := (fun (q145 : ¬Grow (jGoal G) 1 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q145) :); have q147 := (@Iff.mp _ (Tropic.Cmp q6 q16 q9 q27) (@RTrop.grow G (jGoal G) 1 q3)
       (Classical.byContradiction q146) :); have q220 := (fun (q214 : Tropic.Cmp q6 q34 q27 q30) => have q218 := (Tropic.Step.cmp_link _ _ _ _ q214 (Tropic.Step.cmp_link _ _ _ _ q147 q12) :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q32 22 q30 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q217 q218 _ (@Tropic.Mag.plus q6 q32 q16 _ (@Tropic.Mag.weak q6 q32 q16 q16 q9 _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q27 _
       (@Tropic.spot_intro q6 q32 18 q27 23 rfl rfl) q147 q12 (@Tropic.Mag.rootMark q6 q16)) _ (@Tropic.Mag.weak q6 q32 q16 q34 q27 _ (@Tropic.spot_intro q6 q32 18 q27 23 rfl rfl) q30 _ (Tropic.spot_intro q6 q32 22 q30 23 rfl rfl) q214
       (Tropic.Step.cmp_link _ _ _ _ q147 q12) (@Tropic.Mag.twoMark q6 q16))) (@Tropic.checked q6 q32 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q219 :) :);
       have q221 := (Tropic.X.D.small q6 true q27 true q30 q212 q213 q220 :); have q251 := (fun (q197 : ¬Tropic.Promo q6 true q27 q28) => have q243 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q238 q197) q242 :);
       have q246 := (Tropic.X.D.plus q6 true q27 q228 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q212 q241) q241 (Tropic.X.D.negate _ _ _ _ _ q221 q222) q243 q245 :);
       have q249 := (Tropic.X.D.doneNeg q6 true q27 q241 q230 q246 q247 q248 :); (Tropic.Step.cmp_link _ _ _ _ q147 q12 (Tropic.Step.sign_zero _ _ q199 q249) :) :); have q252 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q251) :); have q254 := (fun (q196 : Tropic.Good q6 false false q23) => Tropic.Step.cmp_link _ q34 _ _ q252 (Tropic.Step.cmp_link _ _ _ _ q147 q12) (Tropic.Step.prod_right q6 q26 q23 q28 rfl q196) :);
       have q258 := (fun (q256 : Tropic.Good q6 false false q26) => Tropic.Step.cmp_link _ _ _ _ q147 q12 (Tropic.Step.prod_left q6 q26 q21 q27 rfl q256) :); have q259 := (Tropic.Mag.ofMul q6 q32 q25 (Tropic.Pack.spot (Nat.pow 23 16))
       (Tropic.spot_intro q6 q32 16 q25 23 rfl rfl) q25 (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q6 q32 16 q25 23 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q6 q32 17 q26 23 rfl rfl)
       (Tropic.Op.powTwo q6 q25) q258 :); have q288 := (fun (q285 : Tropic.Good q6 false false q25) => have q286 := (Tropic.Step.prod_left q6 q25 q25 q26 (Tropic.Op.powTwo q6 q25) q285 :); (Tropic.Step.cmp_link _ _ _ _ q147 q12
       (Tropic.Step.prod_left q6 q26 q21 q27 rfl q286) :) :); have q315 := (Tropic.Mag.strong _ _ q42 _ _ _ (Tropic.spot_intro q6 q32 15 q23 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q195 q254 :); have q322 := (fun
       (q111 : Tropic.Cmp q6 q34 q16 q15) => have q280 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q277 _ q279) _ (@Tropic.Mag.plus q6 q32 q186 _ (@Tropic.Mag.weak q6 q32 q186 q34 q15 _
       (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) _ _ q66 (Tropic.Step.cost_lb q6 q15) q69 (Tropic.Mag.twoMark q6 q186)) _ (@Tropic.Mag.weak q6 q32 q186 q34 q16 _ (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl) q15 _
       (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) q111 (Tropic.Step.cmp_link _ q34 _ _ q269 q69) (Tropic.Mag.twoMark q6 q186))) :); have q281 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) _ q280
       (@Tropic.checked q6 q32 _ 23 rfl (@Eq.refl Bool true)) :); have q282 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 18 q27 23 rfl rfl) q147 q12 q281 :);
       have q283 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q186 _ q259) _ q282 :); have q284 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q255 2) _ q283 :); have q294 := (fun (q148 : Tropic.Cmp q6 q34 q25 q24) =>
       have q289 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q32 19 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) (And.right q117) (Tropic.Step.cmp_link _ _ _ _ q148 q288) q190 :);
       have q290 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q289 2) _ (@Tropic.Mag.ofUnit q6 q32 q186 _ (@Tropic.Mag.ofMul q6 q32 q26 _ (Tropic.spot_intro q6 q32 17 q26 23 rfl rfl) q23 _
       (Tropic.spot_intro q6 q32 15 q23 23 rfl rfl) q28 _ (@Tropic.spot_intro q6 q32 20 q28 23 (@Eq.refl (Hy ℝ) q28) rfl) (@Eq.refl (Hy ℝ) q28) (@Tropic.Step.cmp_link q6 q34 q27 q28 q252 (Tropic.Step.cmp_link _ _ _ _ q147 q12)))) :);
       have q291 := (Tropic.Mag.plus _ _ _ _ q290 _ (@Tropic.Mag.plus q6 q32 q186 _ (@Tropic.Mag.weak q6 q32 q186 q34 q27 _ (Tropic.spot_intro q6 q32 18 q27 23 rfl rfl) q28 _ (@Tropic.spot_intro q6 q32 20 q28 23 (@Eq.refl
       (Hy ℝ) q28) rfl) q252 (Tropic.Step.cmp_link _ _ _ _ q147 q12) (Tropic.Mag.twoMark q6 q186)) _ (@Tropic.Mag.times q6 q32 q186 _ (@Tropic.Mag.weak q6 q32 q186 q34 q25 _ (Tropic.spot_intro q6 q32 16 q25 23 rfl rfl) q24 _
       (Tropic.spot_intro q6 q32 19 q24 23 rfl rfl) q148 q288 (Tropic.Mag.twoMark q6 q186)) 2)) :); have q292 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 15 q23 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q195 q254 _ (Tropic.Mag.plus _ _ _ _ q284 _ q291) (@Tropic.checked q6 q32 _ 23 rfl (@Eq.refl Bool true)) :); have q293 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q152 q192) q292 :); (Tropic.Mag.finish _ _ q293 :) :); have q296 := (Tropic.X.D.small q6 false q25 false q24 q295 (Tropic.X.NF.atom q6 q24) q294 :); have q311 := (fun (q144 : ¬Tropic.Cmp q6 q34 q25 q31) =>
       have q302 := (Tropic.X.D.small q6 false q25 true q31 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q295 q299) q301 q144 :); have q307 := (Tropic.X.D.plus _ _ _ _ _ _ q296 (Tropic.X.D.negate _ _ _ _ _ q302 q304) q306 :);
       have q308 := (Tropic.X.D.donePos _ _ _ _ q307 (Tropic.X.NF.atom q6 q25) :); have q309 := (Tropic.Step.prod_left q6 q25 q25 q26 (Tropic.Op.powTwo q6 q25) q308 :); (Tropic.Step.cmp_link _ _ _ _ q147 q12
       (Tropic.Step.prod_left q6 q26 q21 q27 rfl q309) :) :); have q312 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q311) q288 :); have q313 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) _
       (@Tropic.Mag.plus q6 q32 q42 _ (@Tropic.Mag.plus q6 q32 q42 _ (@Tropic.Mag.weak q6 q32 q42 q34 q18 _ (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl)
       (Tropic.Step.cost_ub _ _ q276) q264 q51) _ (Tropic.Mag.marked _ _ _ _ _ q66 q65)) _ (@Tropic.Mag.plus q6 q32 q42 _ q70 _ (@Tropic.Mag.weak q6 q32 q42 q34 q16 _ (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl) q15 _
       (Tropic.spot_intro q6 q32 9 q15 23 rfl rfl) q111 (Tropic.Step.cmp_link _ q34 _ _ q269 q69) q51))) (@Tropic.checked q6 q32 _ 23 rfl (@Eq.refl Bool true)) :); have q314 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 18 q27 23 rfl rfl) q147 q12 q313 :); have q316 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q32 q42 _ (@Tropic.Mag.times q6 q32 q42 _
       (@Tropic.Mag.ofUnit q6 q32 q42 _ (Tropic.Mag.negUnit _ _ _ q46)) 2) _ (@Tropic.Mag.ofUnit q6 q32 q42 _ q259)) _ (Tropic.Mag.plus _ _ _ _ q314 _ q315) :); have q317 := (Tropic.Mag.strong _ _ q42 _ _ _
       (Tropic.spot_intro q6 q32 23 q31 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q143 q312 :); have q318 := (Tropic.Mag.plus _ _ _ _ q317 _ (@Tropic.Mag.ofUnit q6 q32 q42 _ (@Tropic.Mag.ofMul q6 q32 q26 _
       (Tropic.spot_intro q6 q32 17 q26 23 rfl rfl) q23 _ (Tropic.spot_intro q6 q32 15 q23 23 rfl rfl) q28 _ (@Tropic.spot_intro q6 q32 20 q28 23 (@Eq.refl (Hy ℝ) q28) rfl) (@Eq.refl (Hy ℝ) q28) (@Tropic.Step.cmp_link q6 q34 q27 q28 q252
       (Tropic.Step.cmp_link _ _ _ _ q147 q12)))) :); have q319 := (Tropic.Mag.plus _ _ _ _ q318 _ (@Tropic.Mag.plus q6 q32 q42 _ (@Tropic.Mag.weak q6 q32 q42 q34 q27 _ (Tropic.spot_intro q6 q32 18 q27 23 rfl rfl) q28 _
       (@Tropic.spot_intro q6 q32 20 q28 23 (@Eq.refl (Hy ℝ) q28) rfl) q252 (Tropic.Step.cmp_link _ _ _ _ q147 q12) q51) _ (@Tropic.Mag.times q6 q32 q42 _ (@Tropic.Mag.weak q6 q32 q42 q34 q25 _
       (Tropic.spot_intro q6 q32 16 q25 23 rfl rfl) q31 _ (Tropic.spot_intro q6 q32 23 q31 23 rfl rfl) (Classical.byContradiction q311) q288 q51) 2)) :); have q320 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q32 23 q31 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q143 q312 _ (Tropic.Mag.plus _ _ _ _ q316 _ q319) (@Tropic.checked q6 q32 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q64 q320) :) :); have q323 := (Tropic.X.D.small q6 true q16 true q15 q91 (Tropic.X.NF.atom q6 q15) q322 :); have q329 := (fun (q78 : ¬Tropic.Promo q6 false q16 q17) =>
       have q326 := (Tropic.X.D.plus q6 true q16 q103 q96 q95 (Tropic.X.D.negate _ _ _ _ _ q323 q97) (Tropic.X.D.lack _ _ _ _ _ q94 q78) q325 :); have q327 := (Tropic.X.D.doneNeg _ _ _ _ _ q326 (Tropic.X.NF.atom q6 q16) q89 :);
       (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q110) q327 :) :); have q330 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q329) :); have q331 := (Tropic.Step.cmp_link _ q34 _ _ q330
       (Tropic.Step.cmp_link _ q34 _ _ q269 q69) :); have q332 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q32 2 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q32 0 q9 23 rfl rfl) q77 q331 _ (@Tropic.Mag.plus q6 q32 q35 _
       (@Tropic.Mag.plus q6 q32 q35 _ q163 _ (@Tropic.Mag.scaleLB q6 q32 q35 q16 _ (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl))) _ (@Tropic.Mag.plus q6 q32 q35 _ (@Tropic.Mag.weak q6 q32 q35 q34 q18 _
       (Tropic.spot_intro q6 q32 3 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl) (Tropic.Step.cost_ub _ _ q276) q264 q83) _ (@Tropic.Mag.weak q6 q32 q35 q34 q16 _ (Tropic.spot_intro q6 q32 4 q16 23 rfl rfl) q17 _
       (Tropic.spot_intro q6 q32 2 q17 23 rfl rfl) q330 (Tropic.Step.cmp_link _ q34 _ _ q269 q69) q83))) (@Tropic.checked q6 q32 _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q332) :)
     exact Classical.byContradiction q334)
  · intro u; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              let q2 := burn (X e u plus) clip
              have q3 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 509000000 rfl
              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
              let q6 := Q 503500000
              let q7 := Q 509000000
              let q8 := Tropic.Step.one q5
              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (Q_gap q3)
              have q10 := Tropic.Step.cmp_link q5 (Scale.v polish) q7 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
              have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
              have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q11)
              let q13 := Scale.R.val (Scale.res G δ)
              let q14 := δ - q13
              let q15 := Tropic.Step.cost q5 q13
              let q16 := Scale.R.val q2
              let q17 := Scale.R.val (burn (X d u plus) clip)
              let q18 := 1 * q17
              let q19 := q16 - q18
              let q20 := max q19 0
              let q21 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Q 510000000) fun h => q14)) (Tropic.fork q5 3 (fun h => q15) (Tropic.fork q5 4
                                                 (fun h => q13) fun h => q7))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q7) (Tropic.fork q5 7 (fun h => q6) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 9
                (fun h => q20) (Tropic.fork q5 10 (fun h => q16) fun h => q17))) }
              have q22 := Tropic.spot_intro q5 q21 1 (Q 510000000) 9 rfl rfl
              let q23 := Tropic.Step.two q5
              let q24 := Tropic.Mag.join q5 q23 (Scale.v G)
              have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q24)
              have q26 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) q25
              have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q23 (Q 510000000) q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
              have q28 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
              have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ q22 q27 q10 _ q26 q28
              have q31 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q23 q6) q7) (Scale.v G))
              have q32 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q31)
              have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ q22 q27 q10 _ q32 q28
              have q34 := Tropic.spot_intro q5 q21 6 (Tropic.Step.cost q5 q7) 9 rfl rfl
              have q35 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q31))
              have q36 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q9) q35
              have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q7 _ (@Tropic.spot_intro q5 q21 6 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q31))) _ q36
              have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl))) _ q37
              have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) q9 q10 _ q38 (@Tropic.checked q5 q21 _ 9 rfl rfl)
              have q40 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q39) (@Tropic.Mag.forceOut q5 q21 _ q7 q8 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ q22 q12 q10 _ q32 q28)
              have q41 := Tropic.spot_intro q5 q21 8 (Tropic.Step.cost q5 q6) 9 rfl rfl
              have q42 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q31))
              let q44 := Tropic.Step.zero q5
              have q46 := fun (q43 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q44 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q43)
              have q47 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q5 q6) q46 q35
              have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q41 q42) _ q47
              have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl))) _ q48
              have q52 := fun (q30 : ¬Tropic.Cmp q5 (Scale.v G) q6 q8) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) q30 q10 _ q49
                (@Tropic.checked q5 q21 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q50) :)
              have q53 := Tropic.Op.impApp _ _ (@Scale.res_approx G δ) (Classical.byContradiction q52)
              have q54 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q14) (@Iff.refl _) q53
              have q57 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v polish) q8 q20) (@Iff.refl _) (burn_le u clip)
              let q60 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16
              have q73 := fun (q71 : Tropic.Cmp q5 q13 q8 q17) => Iff.mp (@Iff.refl _) (@tail _ qi1 _ _ _ _ h u) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q71)
              let q77 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q77
              have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q82 := Tropic.Op.scaleMul _ q8 q17 q18 _ _ rfl (Tropic.Op.oneRow q5)
              have q83 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q77
              have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 (@Eq.refl Bool true)
              have q85 := Tropic.X.NF.scale q5 q17 q18 q78 q78 0 1 0 0 (@Eq.refl Bool true) q82 (Tropic.X.NF.atom q5 q17) q84
              have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              let q87 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q87
              have q89 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q88
              have q90 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q86 q89
              have q91 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q16 q18) (Tropic.X.NF.atom q5 q16) q85 q90
              have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q93 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
              let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q87
              have q95 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q78 q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q77) q88 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ)
                (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q80 q92 q93
              let q96 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              let q97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q96
              have q98 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q97
              have q99 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q95 q98
              have q100 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q19) (Tropic.X.NF.atom q5 q20) q91 q99
              have q101 := Tropic.X.D.good _ true q16 false _ _ q100 (Tropic.Op.maxX q5 q19 q44)
              have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q78 q94)
              have q107 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q105 q106
              have q108 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q94
              have q109 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q78 q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q77) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q94 q86 q108
              have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q114 := Tropic.X.NF.sub q5 q44 q16 q60 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q88 q94 (Tropic.Op.subRow q5 q44 q16) rfl (Tropic.X.NF.atom q5 q16) q92
              have q116 := Tropic.X.D.good q5 true q60 false q16 q88 (Tropic.X.NF.atom q5 q16) (@Iff.mp _ _ (@RTrop.le G _ q2) (@burn_nn G κ C D _ _))
              have q117 := Tropic.X.D.doneNeg q5 true q60 q88 q94 q116 q114 q113
              have q121 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl)
              have q122 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.negUnit _ _ _ q121)
              have q125 := fun (q123 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q123)
              have q133 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q23 (Scale.v polish)) q6)
              have q134 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q133)
              have q135 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q5 q6) q46 q134
              have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q6 _ q41 (@Tropic.Mag.rightMark q5 _ _ q6 (@Tropic.Mag.rootMark q5 _))) _ q135
              have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ q121) _ q136
              have q138 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q6 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
              have q139 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))))) 9 rfl rfl
              have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) q138 q10 _ q137 q139
              have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q5 q21 _ _ q7 _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) q8 _
                (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q23 _ (Tropic.Mag.leftMark _ _ _ _ q133))) (@Tropic.checked q5 q21 _ 9 rfl
                (@Eq.refl Bool true))
              let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
              let q151 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q153 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q149
              have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q152 q153
              have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q13) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q13) q154
              have q157 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q157 q152 q93
              have q159 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q151)
              have q160 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q157 q159
              have q167 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q121)
              have q168 := Tropic.Mag.scaleLB q5 q21 q24 q13 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl)
              have q169 := Tropic.Mag.plus q5 q21 q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q167 (Tropic.Pack.spot (Nat.pow 9 3)) q168
              have q173 := fun (q1 : ¬Much (dGoal G) q2 1) => have q63 := (fun (q62 : ¬Grow (dGoal G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q64 := (@Iff.mp _ (Tropic.Cmp q5 q13 q8 q16) (@RTrop.grow G (dGoal G) 1 q2)
                (Classical.byContradiction q63) :); have q66 := (fun (q61 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q16) => Tropic.Step.cmp_link _ _ _ _ q64 q10 (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q16) q61) :);
                have q67 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q66) :); have q69 := (fun (q59 : ¬Tropic.Cmp q5 (Scale.v G) q8 q60) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q60) (@Iff.refl _) q67 (@Iff.mpr _ _
                (@Iff.refl _) q59) :); have q76 := (fun (q70 : Tropic.Cmp q5 q23 q16 q17) => have q74 := (Tropic.Step.cmp_link _ _ _ _ q70 (Tropic.Step.cmp_link _ _ _ _ q64 q10) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q5 q21 11 q17 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q73 q74 _ (@Tropic.Mag.plus q5 q21 q13 _ (@Tropic.Mag.weak q5 q21 q13 q13 q8 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q16 _
                (@Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q64 q10 (@Tropic.Mag.rootMark q5 q13)) _ (@Tropic.Mag.weak q5 q21 q13 q23 q16 _ (@Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 11 q17 9 rfl rfl) q70
                (Tropic.Step.cmp_link _ _ _ _ q64 q10) (@Tropic.Mag.twoMark q5 q13))) (@Tropic.checked q5 q21 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q79 := (Tropic.X.D.small q5 true q16 true q17 q78
                (Tropic.X.NF.atom q5 q17) q76 :); have q81 := (Tropic.X.D.negate q5 true q16 q78 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q77) q79 q80 :); have q119 := (fun (q58 : ¬Tropic.Cmp q5 q23 q16 q20) =>
                have q102 := (Tropic.X.D.small q5 true q16 true q20 q97 (Tropic.X.NF.atom q5 q20) q58 :); have q104 := (Tropic.X.D.negate q5 true q16 q97 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q96) q102 q103 :);
                have q110 := (Tropic.X.D.plus _ _ _ _ _ _ q81 (Tropic.X.D.plus _ _ _ _ _ _ q104 q101 q107) q109 :); have q111 := (Tropic.X.D.doneNeg _ _ _ _ _ q110 (Tropic.X.NF.atom q5 q16) q92 :);
                have q112 := (Tropic.X.D.good q5 true q60 true q16 q88 (Tropic.X.NF.atom q5 q16) q111 :); have q115 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate q5 true q60 q88 q94 q112 q113) q114 :); (Tropic.Step.cmp_link _ _ _ _
                (Classical.byContradiction q69) q10 (Tropic.Step.sign_zero _ _ q115 q117) :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q64 q10) :);
                have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q64 q10)
                (Tropic.Mag.twoMark q5 (Scale.v polish)) :); have q131 := (fun (q56 : Tropic.Cmp q5 q23 q15 q8) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) _ _
                (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q56 q125 (Tropic.Mag.twoMark q5 (Scale.v polish)) :); have q127 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q122 _ q126)
                (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q64 q10 q127 :);
                have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q57 q120 _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) (@Tropic.checked q5 q21 _ 9 rfl
                (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q130 :) :); have q148 := (fun (q132 : Tropic.Cmp q5 q23 q13 q6) => have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q23 q15 _
                (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) q13 _ (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q125 q134) _ (@Tropic.Mag.marked q5 q21 _ q6 _ q41 (@Tropic.Mag.rightMark q5 _ _ q6 q133))) _
                (@Tropic.Mag.plus q5 q21 _ _ q135 _ (@Tropic.Mag.weak q5 q21 _ q23 q13 _ (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) q132 (@Tropic.Step.cmp_link q5 q23 q15 q13
                (Tropic.Step.cost_ub _ _ q131) q125) q134)) :); have q142 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) _ q141 (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :);
                have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q64 q10 q142 :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _
                (@Tropic.Mag.weak q5 q21 _ q23 q16 _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q20 _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q64 q10) q134) :);
                have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q57 q120 _ q144 (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :);
                have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q140 q145) q146 :); (Tropic.Mag.finish _ _ q147 :) :); have q150 := (Tropic.X.D.small q5 false q13 false q6 q149 (Tropic.X.NF.atom q5 q6) q148 :);
                have q164 := (fun (q55 : ¬Tropic.Cmp q5 q23 q13 q14) => have q156 := (Tropic.X.D.small q5 false q13 true q14 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q149 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                (⟨0, 1, 0⟩) q151)) q155 q55 :); have q161 := (Tropic.X.D.plus _ _ _ _ _ _ q150 (Tropic.X.D.negate _ _ _ _ _ q156 q158) q160 :); have q162 := (Tropic.X.D.donePos _ _ _ _ q161 (Tropic.X.NF.atom q5 q13) :);
                (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q131) q125 q162 :) :); have q165 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q131) q125 :); have q166 := (Tropic.Step.cmp_link _ _ _ _
                (Classical.byContradiction q164) q165 :); have q170 := (Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.plus q5 q21 q24 _ (@Tropic.Mag.weak q5 q21 q24 q23 q15 _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) q13 _
                (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q125 (@Tropic.Mag.leftMark q5 q24 q23 _ (Tropic.Mag.rootMark q5 q24))) _ (@Tropic.Mag.weak q5 q21 q24 q23 q13 _
                (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) q14 _ (Tropic.spot_intro q5 q21 2 q14 9 rfl rfl) (Classical.byContradiction q164) q165 (@Tropic.Mag.leftMark q5 q24 q23 _ (Tropic.Mag.rootMark q5 q24)))) :);
                have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q54 q166 _ q170 (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :);
                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q171) :)
              exact Classical.byContradiction q173)
  · intro u; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              let q2 := burn (X e u plus) warm
              have q3 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 509000000 rfl
              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
              let q6 := Q 500000000
              let q7 := Q 509000000
              let q8 := Tropic.Step.one q5
              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (Q_gap q3)
              have q10 := Tropic.Step.cmp_link q5 (Scale.v polish) q7 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
              have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
              have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q11)
              let q13 := Scale.R.val (Scale.res G q6)
              let q14 := q6 - q13
              let q15 := Tropic.Step.cost q5 q13
              let q16 := Scale.R.val q2
              let q17 := Scale.R.val (burn (X d u plus) warm)
              let q18 := 1 * q17
              let q19 := q16 - q18
              let q20 := max q19 0
              let q21 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Q 510000000) fun h => q14)) (Tropic.fork q5 3 (fun h => q15) (Tropic.fork q5 4
                                                 (fun h => q13) fun h => q7))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q7) (Tropic.fork q5 7 (fun h => q6) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 9
                (fun h => q20) (Tropic.fork q5 10 (fun h => q16) fun h => q17))) }
              have q22 := Tropic.spot_intro q5 q21 1 (Q 510000000) 9 rfl rfl
              let q23 := Tropic.Step.two q5
              let q24 := Tropic.Mag.join q5 q23 (Scale.v G)
              have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q24)
              have q26 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) q25
              have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q23 (Q 510000000) q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
              have q28 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
              have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ q22 q27 q10 _ q26 q28
              have q31 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q23 q6) q7) (Scale.v G))
              have q32 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q31)
              have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ q22 q27 q10 _ q32 q28
              have q34 := Tropic.spot_intro q5 q21 6 (Tropic.Step.cost q5 q7) 9 rfl rfl
              have q35 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q31))
              have q36 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q9) q35
              have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q7 _ (@Tropic.spot_intro q5 q21 6 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q31))) _ q36
              have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl))) _ q37
              have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) q9 q10 _ q38 (@Tropic.checked q5 q21 _ 9 rfl rfl)
              have q40 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q39) (@Tropic.Mag.forceOut q5 q21 _ q7 q8 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ q22 q12 q10 _ q32 q28)
              have q41 := Tropic.spot_intro q5 q21 8 (Tropic.Step.cost q5 q6) 9 rfl rfl
              have q42 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q31))
              let q44 := Tropic.Step.zero q5
              have q46 := fun (q43 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q44 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q43)
              have q47 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q5 q6) q46 q35
              have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q41 q42) _ q47
              have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl))) _ q48
              have q52 := fun (q30 : ¬Tropic.Cmp q5 (Scale.v G) q6 q8) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) q30 q10 _ q49
                (@Tropic.checked q5 q21 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q50) :)
              have q53 := Tropic.Op.impApp _ _ (@Scale.res_approx G q6) (Classical.byContradiction q52)
              have q54 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q14) (@Iff.refl _) q53
              have q57 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v polish) q8 q20) (@Iff.refl _) (burn_le u warm)
              let q60 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16
              have q73 := fun (q71 : Tropic.Cmp q5 q13 q8 q17) => Iff.mp (@Iff.refl _) (@warm_tail _ qi1 _ _ _ _ h u) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q71)
              let q77 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q77
              have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q82 := Tropic.Op.scaleMul _ q8 q17 q18 _ _ rfl (Tropic.Op.oneRow q5)
              have q83 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q77
              have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 (@Eq.refl Bool true)
              have q85 := Tropic.X.NF.scale q5 q17 q18 q78 q78 0 1 0 0 (@Eq.refl Bool true) q82 (Tropic.X.NF.atom q5 q17) q84
              have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              let q87 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q87
              have q89 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q88
              have q90 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q86 q89
              have q91 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q16 q18) (Tropic.X.NF.atom q5 q16) q85 q90
              have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q93 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
              let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q87
              have q95 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q78 q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q77) q88 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ)
                (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q80 q92 q93
              let q96 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              let q97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q96
              have q98 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q97
              have q99 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q95 q98
              have q100 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q19) (Tropic.X.NF.atom q5 q20) q91 q99
              have q101 := Tropic.X.D.good _ true q16 false _ _ q100 (Tropic.Op.maxX q5 q19 q44)
              have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q78 q94)
              have q107 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q105 q106
              have q108 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q94
              have q109 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q78 q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q77) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q94 q86 q108
              have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q114 := Tropic.X.NF.sub q5 q44 q16 q60 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q88 q94 (Tropic.Op.subRow q5 q44 q16) rfl (Tropic.X.NF.atom q5 q16) q92
              have q116 := Tropic.X.D.good q5 true q60 false q16 q88 (Tropic.X.NF.atom q5 q16) (@Iff.mp _ _ (@RTrop.le G _ q2) (@burn_nn G κ C D _ _))
              have q117 := Tropic.X.D.doneNeg q5 true q60 q88 q94 q116 q114 q113
              have q121 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl)
              have q122 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.negUnit _ _ _ q121)
              have q125 := fun (q123 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q123)
              have q133 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q23 (Scale.v polish)) q6)
              have q134 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q133)
              have q135 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q5 q6) q46 q134
              have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q6 _ q41 (@Tropic.Mag.rightMark q5 _ _ q6 (@Tropic.Mag.rootMark q5 _))) _ q135
              have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ q121) _ q136
              have q138 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q6 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
              have q139 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))))) 9 rfl rfl
              have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) q138 q10 _ q137 q139
              have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q5 q21 _ _ q7 _ (Tropic.spot_intro q5 q21 5 q7 9 rfl rfl) q8 _
                (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q23 _ (Tropic.Mag.leftMark _ _ _ _ q133))) (@Tropic.checked q5 q21 _ 9 rfl
                (@Eq.refl Bool true))
              let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
              have q151 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q149
              let q152 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
              have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
              have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q153 q151
              have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q13) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q13) q154
              have q157 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q157 q153 q93
              have q159 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q152)
              have q160 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q157 q159
              have q167 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q121)
              have q168 := Tropic.Mag.scaleLB q5 q21 q24 q13 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl)
              have q169 := Tropic.Mag.plus q5 q21 q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q167 (Tropic.Pack.spot (Nat.pow 9 3)) q168
              have q173 := fun (q1 : ¬Much (wGoal G) q2 1) => have q63 := (fun (q62 : ¬Grow (wGoal G) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q64 := (@Iff.mp _ (Tropic.Cmp q5 q13 q8 q16) (@RTrop.grow G (wGoal G) 1 q2)
                (Classical.byContradiction q63) :); have q66 := (fun (q61 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q16) => Tropic.Step.cmp_link _ _ _ _ q64 q10 (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q16) q61) :);
                have q67 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q66) :); have q69 := (fun (q59 : ¬Tropic.Cmp q5 (Scale.v G) q8 q60) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q60) (@Iff.refl _) q67 (@Iff.mpr _ _
                (@Iff.refl _) q59) :); have q76 := (fun (q70 : Tropic.Cmp q5 q23 q16 q17) => have q74 := (Tropic.Step.cmp_link _ _ _ _ q70 (Tropic.Step.cmp_link _ _ _ _ q64 q10) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q5 q21 11 q17 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q73 q74 _ (@Tropic.Mag.plus q5 q21 q13 _ (@Tropic.Mag.weak q5 q21 q13 q13 q8 _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q16 _
                (@Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q64 q10 (@Tropic.Mag.rootMark q5 q13)) _ (@Tropic.Mag.weak q5 q21 q13 q23 q16 _ (@Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 11 q17 9 rfl rfl) q70
                (Tropic.Step.cmp_link _ _ _ _ q64 q10) (@Tropic.Mag.twoMark q5 q13))) (@Tropic.checked q5 q21 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q79 := (Tropic.X.D.small q5 true q16 true q17 q78
                (Tropic.X.NF.atom q5 q17) q76 :); have q81 := (Tropic.X.D.negate q5 true q16 q78 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q77) q79 q80 :); have q119 := (fun (q58 : ¬Tropic.Cmp q5 q23 q16 q20) =>
                have q102 := (Tropic.X.D.small q5 true q16 true q20 q97 (Tropic.X.NF.atom q5 q20) q58 :); have q104 := (Tropic.X.D.negate q5 true q16 q97 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q96) q102 q103 :);
                have q110 := (Tropic.X.D.plus _ _ _ _ _ _ q81 (Tropic.X.D.plus _ _ _ _ _ _ q104 q101 q107) q109 :); have q111 := (Tropic.X.D.doneNeg _ _ _ _ _ q110 (Tropic.X.NF.atom q5 q16) q92 :);
                have q112 := (Tropic.X.D.good q5 true q60 true q16 q88 (Tropic.X.NF.atom q5 q16) q111 :); have q115 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate q5 true q60 q88 q94 q112 q113) q114 :); (Tropic.Step.cmp_link _ _ _ _
                (Classical.byContradiction q69) q10 (Tropic.Step.sign_zero _ _ q115 q117) :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q64 q10) :);
                have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q64 q10)
                (Tropic.Mag.twoMark q5 (Scale.v polish)) :); have q131 := (fun (q56 : Tropic.Cmp q5 q23 q15 q8) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) _ _
                (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q56 q125 (Tropic.Mag.twoMark q5 (Scale.v polish)) :); have q127 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q122 _ q126)
                (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q64 q10 q127 :);
                have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q57 q120 _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) (@Tropic.checked q5 q21 _ 9 rfl
                (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q130 :) :); have q148 := (fun (q132 : Tropic.Cmp q5 q23 q13 q6) => have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q23 q15 _
                (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) q13 _ (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q125 q134) _ (@Tropic.Mag.marked q5 q21 _ q6 _ q41 (@Tropic.Mag.rightMark q5 _ _ q6 q133))) _
                (@Tropic.Mag.plus q5 q21 _ _ q135 _ (@Tropic.Mag.weak q5 q21 _ q23 q13 _ (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 7 q6 9 rfl rfl) q132 (@Tropic.Step.cmp_link q5 q23 q15 q13
                (Tropic.Step.cost_ub _ _ q131) q125) q134)) :); have q142 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) _ q141 (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :);
                have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q64 q10 q142 :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _
                (@Tropic.Mag.weak q5 q21 _ q23 q16 _ (Tropic.spot_intro q5 q21 10 q16 9 rfl rfl) q20 _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q64 q10) q134) :);
                have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q20 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q57 q120 _ q144 (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :);
                have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q140 q145) q146 :); (Tropic.Mag.finish _ _ q147 :) :); have q150 := (Tropic.X.D.small q5 false q13 false q6 q149 (Tropic.X.NF.atom q5 q6) q148 :);
                have q164 := (fun (q55 : ¬Tropic.Cmp q5 q23 q13 q14) => have q156 := (Tropic.X.D.small q5 false q13 true q14 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q149 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                (⟨0, 1, 0⟩) q152)) q155 q55 :); have q161 := (Tropic.X.D.plus _ _ _ _ _ _ q150 (Tropic.X.D.negate _ _ _ _ _ q156 q158) q160 :); have q162 := (Tropic.X.D.donePos _ _ _ _ q161 (Tropic.X.NF.atom q5 q13) :);
                (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q131) q125 q162 :) :); have q165 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q131) q125 :); have q166 := (Tropic.Step.cmp_link _ _ _ _
                (Classical.byContradiction q164) q165 :); have q170 := (Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.plus q5 q21 q24 _ (@Tropic.Mag.weak q5 q21 q24 q23 q15 _ (Tropic.spot_intro q5 q21 3 q15 9 rfl rfl) q13 _
                (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q125 (@Tropic.Mag.leftMark q5 q24 q23 _ (Tropic.Mag.rootMark q5 q24))) _ (@Tropic.Mag.weak q5 q21 q24 q23 q13 _
                (@Tropic.spot_intro q5 q21 4 q13 9 rfl rfl) q14 _ (Tropic.spot_intro q5 q21 2 q14 9 rfl rfl) (Classical.byContradiction q164) q165 (@Tropic.Mag.leftMark q5 q24 q23 _ (Tropic.Mag.rootMark q5 q24)))) :);
                have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q8 9 rfl rfl) q54 q166 _ q170 (@Tropic.checked q5 q21 _ 9 rfl (@Eq.refl Bool true)) :);
                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q171) :)
              exact Classical.byContradiction q173)

end Deck

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {I : NSA.Obj.{0}} [HFinite I]
variable {s : Tray (room Ω pos)} {d : Deck s.lab}
variable {k : Seats I} {m : Menu I} {act : HPerm (Packet I) → HPerm Ω}

/-- Correspondence at replicated live bits. -/
def Matches (k : Seats I) (r : Reads) (l : HFinset I) :=
  ∀ j i, ipair live (k (ipair j i)) ∈ r ↔ i ∈ l

/-- Symmetries by dither's bit matching. -/
structure Marked (k : Seats I) (m : Menu I) (act : HPerm (Packet I) → HPerm Ω)
    (d : Deck s.lab) : Prop where
  spin (p : HPerm Pairing) : ∃ g, ∀ u b,
    s.Follows (peak G) g (d.x (p u) b) (d.x u b)
  rotate (p : HPerm I) (u b) :
    s.Follows (peak G) (act (sew p)) (d.x (engage (bankSpin k p) u) b) (d.x u b)
  pos (p) (want : p ∈ m) (l) (ok : Preserves p l) (r) (hit : Matches k r l) :
    s.Follows (peak G) (act p) (d.base r plus) (d.base r plus)
  neg (p) (want : p ∈ m) (l) (ok : Preserves p (oppSet l)) (r) (hit : Matches k r l) :
    s.Follows (peak G) (act p) (d.base r minus) (d.base r minus)

omit [HFinite I] in
theorem preserves_empty (p : HPerm (Packet I)) : Preserves p ∅ := by
  unfold Preserves; (suffices q0 : ∀ {I : Type} (p : (I → Bool) ≃ (I → Bool)) (x y : I → Bool), (∀ (u : I), Membership.mem (γ := Finset I) ∅ u → Eq (α := Bool) (DFunLike.coe (β := fun (x : I → Bool) => I → Bool) p x u : Bool) (DFunLike.coe
                       (β := fun (x : I → Bool) => I → Bool) p y u : Bool)) ↔ ∀ (u : I), Membership.mem (γ := Finset I) ∅ u → x u = y u from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q4 := GermKit.U.standard Type
                        let q8 := Packet I
                        let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) Bit
                        have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          ρ.1.2 → ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i → Bool) (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q4 _ q8 _ (fun i => q2 i → Bool) q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q83 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → (q2
                          (q12.run i) → Bool) ≃ (q2 (q12.run i) → Bool)) (q14 : Rep q12.stage p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage)
                          (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q15 (@Transfer.tr_std q12.stage Type Bool) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          ρ.1.2 → ρ.2) _ _ q16 :); have q78 := (fun (q18 : NSA.Obj.El q8) (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run i)) → Bool) (q21 : Rep q19.stage q18 q20) =>
                          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :);
                          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q22 (@Transfer.tr_std q19.stage Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :);
                          have q76 := (fun (q25 : NSA.Obj.El q8) (q26 : Reidx q19.stage) (q27 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run (q26.run i))) → Bool) (q28 : Rep q26.stage q25 q27) => have q54 := (fun (q29 : NSA.Obj.El I)
                          (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run (q26.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@HFinset.instEmptyCollectionEl._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx
                          (Rep.reidx q3 q12) q19) q26) q30)) :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q26) q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run
                          (q19.run (q26.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q35 q33 :);
                          have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q29 _ q31 q36 q32 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q4 _ q8 _ (fun i => q2 (q12.run (q19.run (q26.run (q30.run i)))) → Bool) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q35
                          (@Transfer.tr_std _ Type Bool))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 (q12.run (q19.run (q26.run (q30.run i)))) → Bool) q39 (@Transfer.Prog.rep_readType _ _ _ _ _
                          (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q35 (@Transfer.tr_std _ Type Bool))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q8 q8) _ p _ (fun i => q13 (q19.run (q26.run
                          (q30.run i)))) q40 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q13 q14 q19) q26) q30) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ q18 _ (fun i => q20 (q26.run
                          (q30.run i))) q41 (@Rep.reidx _ q8 _ q18 _ (@Rep.reidx _ q8 _ q18 q20 q21 q26) q30) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q8 q8 p q18) _ q42 :);
                          have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q35 (@Transfer.tr_std q30.stage Type Bool) :); have q46 := (@Transfer.Prog.models_push q30.stage
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) q45 (HEquiv.eval p q18) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run (q26.run (q30.run i))))⟩, Bool⟩) (fun i => DFunLike.coe (q13 (q19.run
                          (q26.run (q30.run i)))) (q20 (q26.run (q30.run i)))) q44 q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q29 _ q31 q46 q32 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@ieval._proof_1 I Bit (HEquiv.eval p q18) q29) _ q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q8 q8 p q25) _ (@Transfer.Prog.models_push _ _ _ q8 _ q25 _ _ q41
                          (@Rep.reidx _ q8 _ q25 q27 q28 q30)) :); have q50 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) q45 (HEquiv.eval p q25) (fun i => ⟨⟨PUnit.unit, q2
                          (q12.run (q19.run (q26.run (q30.run i))))⟩, Bool⟩) (fun i => DFunLike.coe (q13 (q19.run (q26.run (q30.run i)))) (q27 (q30.run i))) q44 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                          ρ.1.1.2) I _ q29 _ q31 q50 q32 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit (HEquiv.eval p q25) q29) _ q51 :); have q53 := (Transfer.tr_eq _ _ (ieval (HEquiv.eval p q18) q29) (ieval
                          (HEquiv.eval p q25) q29) _ _ q48 q52 :); (Transfer.tr_arrow _ _ _ _ q38 q53 :) :); have q55 := (Transfer.tr_all _ _ (fun (u : NSA.Obj.El I) => Membership.mem (γ := NSA.Obj.El (HFinset I)) ∅ u → ieval
                          (HEquiv.eval p q18) u = ieval (HEquiv.eval p q25) u) (fun (i : ShelfModel.Sample) (u : q2 (q12.run (q19.run (q26.run i)))) => Membership.mem (γ := Finset (q2 (q12.run (q19.run (q26.run i))))) ∅ u → Eq (α := Bool)
                          (DFunLike.coe (F := (q2 (q12.run (q19.run (q26.run i))) → Bool) ≃ (q2 (q12.run (q19.run (q26.run i))) → Bool)) (β := fun (x : q2 (q12.run (q19.run (q26.run i))) → Bool) => q2 (q12.run (q19.run (q26.run i))) → Bool)
                          (q13 (q19.run (q26.run i))) (q20 (q26.run i)) u : Bool) (DFunLike.coe (F := (q2 (q12.run (q19.run (q26.run i))) → Bool) ≃ (q2 (q12.run (q19.run (q26.run i))) → Bool)) (β := fun (x : q2 (q12.run (q19.run
                          (q26.run i))) → Bool) => q2 (q12.run (q19.run (q26.run i))) → Bool) (q13 (q19.run (q26.run i))) (q27 i) u : Bool)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q26) q54 :); have q74 := (fun (q56 : NSA.Obj.El I)
                          (q57 : Reidx q26.stage) (q58 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run (q26.run (q57.run i))))) (q59 : Rep q57.stage q56 q58) => have q60 := (Rep.reidx (Rep.reidx (Rep.reidx
                          (Rep.reidx q3 q12) q19) q26) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q12.run (q19.run (q26.run (q57.run i))))) (@Transfer.Prog.models_empty q57.stage) q60 :);
                          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q61 q62 :);
                          have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q56 _ q58 q63 q59 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q4 _ Bit _ (fun i => Bool) q61 (@Transfer.tr_std q57.stage Type Bool) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) _ q18 _ (fun i => q20 (q26.run (q57.run i))) q66
                          (Rep.reidx (Rep.reidx q21 q26) q57) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q56 _ q58 q67 q59 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit q18 q56) _ q68 :);
                          have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) _ q25 _ (fun i => q27 (q57.run i)) q66 (@Rep.reidx _ q8 _ q25 q27 q28 q57) :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
                          ρ.1.1.2) I _ q56 _ q58 q70 q59 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit q25 q56) _ q71 :); have q73 := (Transfer.tr_eq _ _ (ieval q18 q56) (ieval q25 q56) _ _ q69 q72 :);
                          (Transfer.tr_arrow _ _ _ _ q65 q73 :) :); have q75 := (Transfer.tr_all _ _ (fun (u : NSA.Obj.El I) => Membership.mem (γ := NSA.Obj.El (HFinset I)) ∅ u → ieval q18 u = ieval q25 u) (fun (i : ShelfModel.Sample)
                          (u : q2 (q12.run (q19.run (q26.run i)))) => Membership.mem (γ := Finset (q2 (q12.run (q19.run (q26.run i))))) ∅ u → q20 (q26.run i) u = q27 i u) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q19) q26) q74 :);
                          (Transfer.tr_iff _ _ _ _ q55 q75 :) :); (Transfer.tr_all q8 _ (fun (y : NSA.Obj.El q8) => (∀ (u : NSA.Obj.El I), Membership.mem (γ := NSA.Obj.El (HFinset I)) ∅ u → ieval (HEquiv.eval p q18) u = ieval
                          (HEquiv.eval p y) u) ↔ ∀ (u : NSA.Obj.El I), Membership.mem (γ := NSA.Obj.El (HFinset I)) ∅ u → ieval q18 u = ieval y u) (fun (i : ShelfModel.Sample) (y : q2 (q12.run (q19.run i)) → Bool) => (∀ (u : q2 (q12.run
                          (q19.run i))), Membership.mem (γ := Finset (q2 (q12.run (q19.run i)))) ∅ u → Eq (α := Bool) (DFunLike.coe (F := (q2 (q12.run (q19.run i)) → Bool) ≃ (q2 (q12.run (q19.run i)) → Bool)) (β := fun (x : q2 (q12.run
                          (q19.run i)) → Bool) => q2 (q12.run (q19.run i)) → Bool) (q13 (q19.run i)) (q20 i) u : Bool) (DFunLike.coe (F := (q2 (q12.run (q19.run i)) → Bool) ≃ (q2 (q12.run (q19.run i)) → Bool)) (β := fun (x : q2 (q12.run
                          (q19.run i)) → Bool) => q2 (q12.run (q19.run i)) → Bool) (q13 (q19.run i)) y u : Bool)) ↔ ∀ (u : q2 (q12.run (q19.run i))), Membership.mem (γ := Finset (q2 (q12.run
                          (q19.run i)))) ∅ u → q20 i u = y u) q24 q76 :) :); have q79 := (Transfer.tr_all q8 _ (fun (x : NSA.Obj.El q8) => ∀ (y : NSA.Obj.El q8), (∀ (u : NSA.Obj.El I), Membership.mem (γ := NSA.Obj.El
                          (HFinset I)) ∅ u → ieval (HEquiv.eval p x) u = ieval (HEquiv.eval p y) u) ↔ ∀ (u : NSA.Obj.El I), Membership.mem (γ := NSA.Obj.El (HFinset I)) ∅ u → ieval x u = ieval y u) (fun (i : ShelfModel.Sample) (x : q2
                          (q12.run i) → Bool) => ∀ (y : q2 (q12.run i) → Bool), (∀ (u : q2 (q12.run i)), Membership.mem (γ := Finset (q2 (q12.run i))) ∅ u → Eq (α := Bool) (DFunLike.coe (β := fun (x : q2 (q12.run i) → Bool) => q2
                          (q12.run i) → Bool) (q13 i) x u : Bool) (DFunLike.coe (β := fun (x : q2 (q12.run i) → Bool) => q2 (q12.run i) → Bool) (q13 i) y u : Bool)) ↔ ∀ (u : q2 (q12.run i)), Membership.mem (γ := Finset (q2
                          (q12.run i))) ∅ u → x u = y u) q17 q78 :); have q81 := (fun (q80 : ShelfModel.Sample) => @q0 (q2 (q12.run q80)) (q13 q80) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q79 q81) :) :);
                          (Transfer.discharge _ _ (HPerm q8) _ _ q11 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q84 :)
                        exact Transfer.doneClose _ _ q86); clear I preserves_empty p; intro I p); simp

theorem preserves_all (p : HPerm (Packet I)) : Preserves p (oppSet ∅) := by
  unfold Preserves; (suffices q0 : ∀ {I : Type} [inst : Finite I] (p : (I → Bool) ≃ (I → Bool)) (x y : I → Bool), (∀ u ∈ Set.Finite.toFinset (oppSet._proof_1
                       ⟨⟨⟨PUnit.unit, I⟩, ∅⟩, inst⟩), DFunLike.coe p x u = DFunLike.coe p y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, I⟩, ∅⟩, inst⟩), x u = y u from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        let q4 := GermKit.U.standard Type
                        let q11 := Packet I
                        let q37 : (NSA.Obj.El (HFinset I)) := ∅
                        let q43 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I
                        let q44 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) q43 q37
                        let q56 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q43 Bit
                        have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q100 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) =>
                          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q4 _ Bit _ (fun i => Bool) q8 (@Transfer.tr_std q6.stage Type Bool) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                          Type) q4 _ q11 _ (fun i => q2 (q6.run i) → Bool) (@Transfer.Prog.models_empty q6.stage) q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q6.run i) → Bool) q12 q10 :);
                          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q99 := (fun (q15 : Reidx q6.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q6.run (q15.run i)) → Bool) ≃ (q2 (q6.run
                          (q15.run i)) → Bool)) (q17 : Rep q15.stage p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
                          (Rep.reidx q3 q6) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q18 (@Transfer.tr_std q15.stage Type Bool) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          ρ.1.2 → ρ.2) _ _ q19 :); have q94 := (fun (q21 : NSA.Obj.El q11) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q6.run (q15.run (q22.run i))) → Bool) (q24 : Rep q22.stage q21 q23) =>
                          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q15.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q15) q22) :);
                          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q25 (@Transfer.tr_std q22.stage Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                          have q92 := (fun (q28 : NSA.Obj.El q11) (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → q2 (q6.run (q15.run (q22.run (q29.run i)))) → Bool) (q31 : Rep q29.stage q28 q30) => have q32 := (Rep.reidx
                          (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q15) q22) q29 :); have q65 := (fun (q33 : NSA.Obj.El I) (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → q2 (q6.run (q15.run (q22.run (q29.run (q34.run i))))))
                          (q36 : Rep q34.stage q33 q35) => have q39 := (fun (q38 : ShelfModel.Sample) => q7 (q15.run (q22.run (q29.run (q34.run q38)))) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@HFinset.instEmptyCollectionEl._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ q32 q34)) :); have q41 := (Transfer.Prog.models_push _
                          (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q15.run (q22.run (q29.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q4 _ I _ q32 q34) :); have q42 := (Transfer.Prog.models_push _
                          (fun ρ => Finset ρ.2) (HFinset I) _ q37 _ (fun i => ∅) q41 q40 :); have q45 := (@Transfer.Prog.models_assumeProof q34.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ q44 qi1 (fun i =>
                          ⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run (q34.run i)))))⟩, ∅⟩) q39 q42 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ qi1 q37) _ q45 :);
                          have q47 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) q43 (oppSet q37) (fun i => ⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run (q34.run i)))))⟩) (fun i =>
                          Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run (q34.run i)))))⟩, ∅⟩, q7 (q15.run (q22.run (q29.run (q34.run i))))⟩)) q41 q46 :); have q48 := (Transfer.Prog.models_push _
                          (fun ρ => ρ.1.2) I _ q33 _ q35 q47 q36 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q6.run
                          (q15.run (q22.run (q29.run (q34.run i))))) → Bool) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 q43 _ _ _ q41
                          (@Transfer.tr_std _ Type Bool))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q6.run (q15.run (q22.run (q29.run (q34.run i))))) → Bool) q50
                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 q43 _ _ _ q41 (@Transfer.tr_std _ Type Bool))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q11 q11) _ p _
                          (fun i => q16 (q22.run (q29.run (q34.run i)))) q51 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q22) q29) q34) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ q21 _
                          (fun i => q23 (q29.run (q34.run i))) q52 (@Rep.reidx _ q11 _ q21 _ (@Rep.reidx _ q11 _ q21 q23 q24 q29) q34) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q11 q11 p q21) _ q53 :);
                          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q41 (@Transfer.tr_std q34.stage Type Bool) :); have q57 := (@Transfer.Prog.models_push q34.stage
                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) q56 (HEquiv.eval p q21) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run (q34.run i)))))⟩, Bool⟩) (fun i => DFunLike.coe (q16
                          (q22.run (q29.run (q34.run i)))) (q23 (q29.run (q34.run i)))) q55 q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q33 _ q35 q57 q36 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@ieval._proof_1 I Bit (HEquiv.eval p q21) q33) _ q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q11 q11 p q28) _ (@Transfer.Prog.models_push _ _ _ q11 _ q28 _ _ q52
                          (@Rep.reidx _ q11 _ q28 q30 q31 q34)) :); have q61 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) q56 (HEquiv.eval p q28) (fun i =>
                          ⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run (q34.run i)))))⟩, Bool⟩) (fun i => DFunLike.coe (q16 (q22.run (q29.run (q34.run i)))) (q30 (q34.run i))) q55 q60 :); have q62 := (Transfer.Prog.models_push _
                          (fun ρ => ρ.1.1.2) I _ q33 _ q35 q61 q36 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit (HEquiv.eval p q28) q33) _ q62 :); have q64 := (Transfer.tr_eq _ _ (ieval (HEquiv.eval p q21) q33)
                          (ieval (HEquiv.eval p q28) q33) _ _ q59 q63 :); (Transfer.tr_arrow _ _ _ _ q49 q64 :) :); have q66 := (Transfer.tr_all _ _ (fun u => u ∈ oppSet q37 → ieval (HEquiv.eval p q21) u = ieval (HEquiv.eval p q28) u)
                          (fun i u => u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run i))))⟩, ∅⟩, q7 (q15.run (q22.run (q29.run i)))⟩) → DFunLike.coe (q16 (q22.run (q29.run i))) (q23
                          (q29.run i)) u = DFunLike.coe (q16 (q22.run (q29.run i))) (q30 i) u) q32 q65 :); have q90 := (fun (q67 : NSA.Obj.El I) (q68 : Reidx q29.stage) (q69 : (i : ShelfModel.Sample) → q2 (q6.run (q15.run (q22.run (q29.run
                          (q68.run i)))))) (q70 : Rep q68.stage q67 q69) => have q72 := (fun (q71 : ShelfModel.Sample) => q7 (q15.run (q22.run (q29.run (q68.run q71)))) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
                          (fun i => q2 (q6.run (q15.run (q22.run (q29.run (q68.run i)))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ I _ q32 q68) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@HFinset.instEmptyCollectionEl._proof_1 I) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ q37 _ (fun i => ∅) q73 q74 :);
                          have q76 := (@Transfer.Prog.models_assumeProof q68.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ q44 qi1 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run
                          (q68.run i)))))⟩, ∅⟩) q72 q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ qi1 q37) _ q76 :); have q78 := (@Transfer.Prog.models_push q68.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
                          Finset ρ.2) (HFinset I) q43 (oppSet q37) (fun i => ⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run (q68.run i)))))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run
                          (q29.run (q68.run i)))))⟩, ∅⟩, q7 (q15.run (q22.run (q29.run (q68.run i))))⟩)) q73 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q67 _ q69 q78 q70 :);
                          have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q73 (@Transfer.tr_std q68.stage Type Bool) :);
                          have q82 := (Rep.reidx (@Rep.reidx _ q11 _ q21 q23 q24 q29) q68 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) _ q21 _ (fun i => q23 (q29.run (q68.run i))) q81 q82 :);
                          have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q67 _ q69 q83 q70 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit q21 q67) _ q84 :); have q86 := (Transfer.Prog.models_push _
                          (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) _ q28 _ (fun i => q30 (q68.run i)) q81 (@Rep.reidx _ q11 _ q28 q30 q31 q68) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q67 _ q69 q86 q70 :);
                          have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit q28 q67) _ q87 :); have q89 := (Transfer.tr_eq _ _ (ieval q21 q67) (ieval q28 q67) _ _ q85 q88 :); (Transfer.tr_arrow _ _ _ _ q80 q89 :) :);
                          have q91 := (Transfer.tr_all _ _ (fun u => u ∈ oppSet q37 → ieval q21 u = ieval q28 u) (fun i u => u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run (q22.run (q29.run i))))⟩, ∅⟩, q7
                          (q15.run (q22.run (q29.run i)))⟩) → q23 (q29.run i) u = q30 i u) q32 q90 :); (Transfer.tr_iff _ _ _ _ q66 q91 :) :); (@Transfer.tr_all q22.stage q11 (fun i => q2 (q6.run (q15.run (q22.run i))) → Bool) (fun y =>
                          (∀ u ∈ oppSet q37, ieval (HEquiv.eval p q21) u = ieval (HEquiv.eval p y) u) ↔ ∀ u ∈ oppSet q37, ieval q21 u = ieval y u) (fun i y => (∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run
                          (q22.run i)))⟩, ∅⟩, q7 (q15.run (q22.run i))⟩), DFunLike.coe (q16 (q22.run i)) (q23 i) u = DFunLike.coe (q16 (q22.run i)) y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run
                          (q22.run i)))⟩, ∅⟩, q7 (q15.run (q22.run i))⟩), q23 i u = y u) q27 q92 :) :); have q95 := (Transfer.tr_all q11 _ (fun x => ∀ (y : NSA.Obj.El q11), (∀ u ∈ oppSet q37, ieval (HEquiv.eval p x) u = ieval
                          (HEquiv.eval p y) u) ↔ ∀ u ∈ oppSet q37, ieval x u = ieval y u) (fun i x => ∀ (y : q2 (q6.run (q15.run i)) → Bool), (∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run i))⟩, ∅⟩, q7
                          (q15.run i)⟩), DFunLike.coe (q16 i) x u = DFunLike.coe (q16 i) y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q2 (q6.run (q15.run i))⟩, ∅⟩, q7 (q15.run i)⟩), x u = y u) q20 q94 :);
                          have q97 := (fun (q96 : ShelfModel.Sample) => @q0 _ (q7 (q15.run q96)) (q16 q96) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q95 q97) :) :); (Transfer.discharge _ _ (HPerm q11) _ _ q14 q99 :) :);
                          (Transfer.dischargeProof _ _ _ qi1 _ q5 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q101 :)
                        exact Transfer.doneClose _ _ q103); rename_i qc0; clear I qc0 preserves_all p; intro I _ p); intro x y
  simp [← funext_iff]

open Dither

theorem Marked.transfer [Cloudy Ω] (marked : Marked k m act d)
    (A : Projector (peak G) s (tilt G)) {e : Deck A.lab}
    (w : d.Wed A.glass.cable e) :
    e.Even ∧ e.Accent k m (fun p => every _ (act p)) := by
  have turn (g r r' b) (a : s.Follows (peak G) g (d.base r b) (d.base r' b)) :
      (e.base r b).pull (every _ g) ≈ᵣ[peak G] e.base r' b :=
    A.follow (w _) (w _) a
  have spin (p u) : e.Spot (every _ (act (sew p))) (engage (bankSpin k p) u) u :=
    fun b => turn _ _ _ _ (marked.rotate p u b)
  constructor
  · intro p
    obtain ⟨g,y⟩ := marked.spin p
    exact ⟨every _ g,fun u b => turn _ _ _ _ (y u b)⟩
  constructor
  · intro p i; rw [← engage_live]; exact spin _ _
  · intro p w l ok
    exact turn _ _ _ _ (marked.pos p w l ok _ (shelf_at k l))
  · intro p w l ok
    exact turn _ _ _ _ (marked.neg p w l ok _ (shelf_at k l))
  · intro p i; simpa [engage_spare] using spin p (ipair spare i)
  · intro p w i b
    have hit : Matches k {ipair spare i} ∅ := by
      unfold Matches; (suffices q0 : ∀ (capture : ℕ) {I : Type} (capture_1 : ℕ) (i : Fin capture_1) {k : Fin capture × I ↪ Fin capture_1} (j : Fin capture) (i_1 : I), Membership.mem (α := Bool × Fin capture_1) (γ := Finset
                         (Bool × Fin capture_1)) {(true, i)} ((false, DFunLike.coe (β := fun (x : Fin capture × I) => Fin capture_1) k (j, i_1)) : Bool × Fin capture_1) ↔ Membership.mem (γ := Finset I) ∅ i_1 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q6 := GermKit.U.standard Type
                          let q15 := ProdObj (HFin J) I
                          have q39 := @HFinset.instSingletonEl._proof_1 Pairing (ipair spare i)
                          have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 505000000) q2) => have q84 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q82 := (fun
                            (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 (QN 506000000) q7) => have q80 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q7 (q9.run i))) (q11 : Rep q9.stage i q10) =>
                            have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run i)) q12
                            (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Fin (q2 (q9.run i)) × q4
                            (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q9.run i))) q16 (@Transfer.Prog.rep_readType _ _ _ _ _
                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q7 q8 q9))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q17 :);
                            have q79 := (fun (q19 : Reidx q9.stage) (q20 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q19.run i))) × q4 (q9.run (q19.run i)) ↪ Fin (q7 (q9.run (q19.run i)))) (q21 : Rep q19.stage k q20) =>
                            have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q9.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q9) q19) :);
                            have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q73 := (fun (q24 : NSA.Obj.El (HFin J)) (q25 : Reidx q19.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q19.run
                            (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q71 := (fun (q28 : NSA.Obj.El I) (q29 : Reidx q25.stage) (q30 : (i : ShelfModel.Sample) → q4 (q9.run (q19.run (q25.run (q29.run i)))))
                            (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage Type Bool) :);
                            have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q19) q25) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q7 (q9.run (q19.run (q25.run (q29.run i)))))
                            (@Transfer.Prog.models_empty q29.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7
                            (q9.run (q19.run (q25.run (q29.run i)))))) q32 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _
                            (fun i => Bool × Fin (q7 (q9.run (q19.run (q25.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) q37 :); have q40 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                            (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Bit) Bank) spare (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q7
                            (q9.run (q19.run (q25.run (q29.run i)))))⟩) (fun i => true) q36 (@Transfer.tr_std q29.stage Bool true) :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q19) q25) q29 :);
                            have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bank _ i _ (fun i => q10 (q19.run (q25.run (q29.run i)))) q40 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@ipair._proof_1 Bit Bank spare i) _ q42 :); have q44 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) Pairing (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) q6 Transfer.Prog.empty Pairing) (ipair spare i) (fun i => ⟨PUnit.unit, Bool × Fin (q7 (q9.run (q19.run (q25.run (q29.run i)))))⟩) (fun i => (true, q10 (q19.run (q25.run (q29.run i))))) q38 q43 :);
                            have q45 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Pairing) ({ipair spare i})
                            (fun i => ⟨PUnit.unit, Bool × Fin (q7 (q9.run (q19.run (q25.run (q29.run i)))))⟩) (fun i => {(true, q10 (q19.run (q25.run (q29.run i))))}) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q44) :);
                            have q46 := (@ipair._proof_1 Bit Bank live (Patch.eval k (ipair q24 q28)) :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q19) q25) q29 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                            (fixed ℕ) _ J _ (fun i => q2 (q9.run (q19.run (q25.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :);
                            have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin J) _ (fun i => Fin (q2 (q9.run (q19.run (q25.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) q49 :); have q51 := (Rep.reidx
                            (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q19) q25) q29 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run (q19.run (q25.run (q29.run i))))) q50 q51 :);
                            have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => Fin (q2 (q9.run (q19.run (q25.run (q29.run i))))) × q4
                            (q9.run (q19.run (q25.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q7 (q9.run (q19.run (q25.run
                            (q29.run i)))))) q54 q35 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q15 Bank) _ k _ (fun i => q20 (q25.run (q29.run i))) q55 (@Rep.reidx _ _ _ k _
                            (@Rep.reidx _ _ _ k q20 q21 q25) q29) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin J) _ q24 _ (fun i => q26 (q29.run i)) q52 (@Rep.reidx _ _ _ q24 q26 q27 q29) :);
                            have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q28 _ q30 q57 q31 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (HFin J) I q24 q28) _ q58 :);
                            have q60 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ↪ ρ.2)) (fun ρ => ρ.1.1.2) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                            ρ.1.2 ↪ ρ.2) (Patch q15 Bank) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q15) Bank) k) (ipair q24 q28) (fun i =>
                            ⟨⟨⟨PUnit.unit, Fin (q2 (q9.run (q19.run (q25.run (q29.run i))))) × q4 (q9.run (q19.run (q25.run (q29.run i))))⟩, Fin (q7 (q9.run (q19.run (q25.run (q29.run i)))))⟩, q20 (q25.run (q29.run i))⟩) (fun i => (q26
                            (q29.run i), q30 i)) q56 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q15 Bank k (ipair q24 q28)) _ q60 :); have q62 := (@Transfer.Prog.models_push q29.stage
                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Bit) Bank) live
                            (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q7 (q9.run (q19.run (q25.run (q29.run i)))))⟩) (fun i => false) q36 (@Transfer.tr_std q29.stage Bool false) :); have q63 := (@Transfer.Prog.models_push q29.stage
                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Bank (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                            Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Bit) Bank) live) (Patch.eval k (ipair q24 q28)) (fun i => ⟨⟨⟨PUnit.unit, Bool⟩, Fin (q7 (q9.run (q19.run (q25.run
                            (q29.run i)))))⟩, false⟩) (fun i => DFunLike.coe (q20 (q25.run (q29.run i))) (q26 (q29.run i), q30 i)) q62 q61 :); have q64 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
                            (fun ρ => ρ.1.2) Pairing (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Pairing) {ipair spare i})
                            (ipair live (Patch.eval k (ipair q24 q28))) (fun i => ⟨⟨PUnit.unit, Bool × Fin (q7 (q9.run (q19.run (q25.run (q29.run i)))))⟩, {(true, q10 (q19.run (q25.run (q29.run i))))}⟩) (fun i => (false, DFunLike.coe (q20
                            (q25.run (q29.run i))) (q26 (q29.run i), q30 i))) q45 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q63) :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q64 :);
                            have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ I _ _ (@Transfer.Prog.models_empty q29.stage) q51) :);
                            have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run (q19.run (q25.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q51 :); have q68 := (Transfer.Prog.models_push _
                            (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q67 q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q28 _ q30 q68 q31 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                            ρ.2 ∈ ρ.1.2) _ _ q69 :); (Transfer.tr_iff _ _ _ _ q65 q70 :) :); (@Transfer.tr_all q25.stage I (fun i => q4 (q9.run (q19.run (q25.run i)))) (fun (i_1 : NSA.Obj.El I) => Membership.mem
                            (γ := NSA.Obj.El Reads) {ipair spare i} (ipair live (Patch.eval k (ipair q24 i_1))) ↔ Membership.mem (γ := NSA.Obj.El (HFinset I)) ∅ i_1) (fun (i : ShelfModel.Sample) (i_1 : q4 (q9.run (q19.run (q25.run i)))) =>
                            Membership.mem (α := Bool × Fin (q7 (q9.run (q19.run (q25.run i))))) (γ := Finset (Bool × Fin (q7 (q9.run (q19.run (q25.run i)))))) {(true, q10 (q19.run (q25.run i)))} ((false, DFunLike.coe (F := Fin (q2 (q9.run
                            (q19.run (q25.run i)))) × q4 (q9.run (q19.run (q25.run i))) ↪ Fin (q7 (q9.run (q19.run (q25.run i))))) (β := fun (x : Fin (q2 (q9.run (q19.run (q25.run i)))) × q4 (q9.run (q19.run (q25.run i)))) => Fin (q7
                            (q9.run (q19.run (q25.run i))))) (q20 (q25.run i)) (q26 i, i_1)) : Bool × Fin (q7 (q9.run (q19.run (q25.run i))))) ↔ Membership.mem (γ := Finset (q4 (q9.run (q19.run (q25.run i))))) ∅ i_1) (Rep.reidx (Rep.reidx
                            (Rep.reidx q5 q9) q19) q25) q71 :) :); have q74 := (Transfer.tr_all (HFin J) _ (fun (j : NSA.Obj.El (HFin J)) => ∀ (i_1 : NSA.Obj.El I), Membership.mem (γ := NSA.Obj.El Reads) {ipair spare i} (ipair live
                            (Patch.eval k (ipair j i_1))) ↔ Membership.mem (γ := NSA.Obj.El (HFinset I)) ∅ i_1) (fun (i : ShelfModel.Sample) (j : Fin (q2 (q9.run (q19.run i)))) => ∀ (i_1 : q4 (q9.run (q19.run i))), Membership.mem
                            (α := Bool × Fin (q7 (q9.run (q19.run i)))) (γ := Finset (Bool × Fin (q7 (q9.run (q19.run i))))) {(true, q10 (q19.run i))} ((false, DFunLike.coe (β := fun (x : Fin (q2 (q9.run (q19.run i))) × q4 (q9.run
                            (q19.run i))) => Fin (q7 (q9.run (q19.run i)))) (q20 i) (j, i_1)) : Bool × Fin (q7 (q9.run (q19.run i)))) ↔ Membership.mem (γ := Finset (q4 (q9.run (q19.run i)))) ∅ i_1) q23 q73 :); have q77 := (fun
                            (q75 : ShelfModel.Sample) => @q0 (q2 (q9.run (q19.run q75))) (q4 (q9.run (q19.run q75))) (q7 (q9.run (q19.run q75))) (q10 (q19.run q75)) (q20 q75) :); (Transfer.doneBase q19.stage _
                            (Transfer.finish _ _ q74 q77) :) :); (Transfer.discharge _ _ (Seats I) _ _ q18 q79 :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                            (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty q1) q8)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                            (Type 1) Type) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q86 :)
                          exact Transfer.doneClose _ _ q88); rename_i qc2 _ _; clear I qc2 k m act transfer marked spin p w i; intro capture I capture i k); simp
    rcases signs b with rfl|rfl
    · exact turn _ _ _ _ (marked.pos p w _ (preserves_empty p) _ hit)
    · exact turn _ _ _ _ (marked.neg p w _ (preserves_all p) _ hit)

variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}

/-- Finish from launch via first dither and `Deck.play`. Applied in `Second`. -/
theorem finale [Cloudy Ω] {O : C.Obj} {P : Recipient B}
    (fields : Fields O P) (store : Solid O V) (size : Seating k)
    (pack : s.Packed (peak G)) (big : (tilt G).B⁻¹ ≺ₐ[peak G] s.share)
    (box : d.Box rawRad) (first : d.First) (mark : Marked k m act d)
    (r : Sampling (fun p => every (tilt G).Col (every (tilt G).Col (act p)))) :
    Show P m := by
  obtain ⟨A⟩ := screen pack big
  obtain ⟨e,w,b,cost⟩ := Deck.flash box (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             have q4 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 rawRad
                                             have q5 := Tropic.Op.subRow q3 (hintCast 0) (hintCast (hnatCast (QN 507100000)))
                                             let q6 := Tropic.Step.zero q3
                                             have q7 := Tropic.Op.aliasEq q3 (hintCast 0) q6 Cash.NSARules.int_zero
                                             have q8 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q3)))
                                             have q9 := Tropic.X.NF.scale q3 q6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q7 rfl q8
                                             have q10 := Tropic.Op.aliasEq q3 (hintCast (hnatCast (QN 507100000))) (hnatCast (QN 507100000)) (Cash.NSARules.int_nat (QN 507100000))
                                             have q11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507100000)) 1 (@Cash.Proof.eps (NSA.Obj.El
                                               (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                             have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                             have q13 := Tropic.X.NF.scale q3 (hnatCast (QN 507100000)) (hintCast (hnatCast (QN 507100000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                               (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507100000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507100000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 (hnatCast (QN 507100000))) q12
                                             have q14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507100000)) 1 (@Cash.Proof.eps (NSA.Obj.El
                                               (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q15 := Tropic.X.D.good q3 true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507100000)))) false (hnatCast (QN 507100000)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507100000)) 1 (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                               (Tropic.X.NF.atom q3 (hnatCast (QN 507100000))) (Cash.NSARules.nat_nonneg (QN 507100000))
                                             have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507100000)) 1 (@Cash.Proof.eps (NSA.Obj.El
                                               (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q17 := Tropic.X.D.doneNeg _ _ _ _ _ q15 (Tropic.X.NF.sub _ _ _ _ _ _ _ q5 q9 q13 q14) q16
                                             have q18 := @Iff.mpr _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507100000))))) q4 q17
                                             exact Classical.byContradiction (fun (q1 : ¬0 ≤ rawRad) => q1 q18))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       let q2 := fixed ℝ
                                                                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                       let q5 := QN 507100000
                                                                                                                       let q6 : (Hy ℝ) := hnatCast q5
                                                                                                                       let q7 : (Hy ℝ) := hintCast (hnatCast q5)
                                                                                                                       let q8 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 1 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                                                                                         (Tropic.X.NF.setup q4))
                                                                                                                       let q9 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q8
                                                                                                                       have q10 := Tropic.X.D.good q4 true q7 false q6 q9 (Tropic.X.NF.atom q4 q6) (Cash.NSARules.nat_nonneg q5)
                                                                                                                       have q11 := Tropic.Op.aliasEq q4 q7 q6 (Cash.NSARules.int_nat q5)
                                                                                                                       have q12 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q8
                                                                                                                       have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
                                                                                                                       have q14 := Tropic.X.NF.scale q4 q6 q7 q9 q9 0 1 0 0 (@Eq.refl Bool true) q11 (Tropic.X.NF.atom q4 q6) q13
                                                                                                                       let q15 := Q 507100000
                                                                                                                       let q17 := Tropic.Step.two q4
                                                                                                                       have q18 := @Nat.le_of_ble_eq_true (Nat.succ 507100000) 509000000 rfl
                                                                                                                       let q19 := Tropic.Step.one q4
                                                                                                                       have q20 := @Iff.mp _ (¬Tropic.Cmp q4 q15 (Q 509000000) q19) (@Iff.refl _) (Q_gap q18)
                                                                                                                       let q21 := Scale.v (QS 509000000)
                                                                                                                       have q22 := Tropic.Step.cmp_link q4 q21 (Q 509000000) q19 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                                                       have q25 := fun (q23 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q4 true true q15)
                                                                                                                         (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q15 true q23)
                                                                                                                       let q26 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q19) (Tropic.fork q4 1 (fun h => q15) fun h => Tropic.Step.cost q4 q15)) (Tropic.fork q4 3
                                                                                                                         (fun h => q7) (Tropic.fork q4 4 (fun h => q6) fun h => Q 509000000)) }
                                                                                                                       have q27 := Tropic.spot_intro q4 q26 2 (Tropic.Step.cost q4 q15) 11 rfl rfl
                                                                                                                       have q28 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q17 q21) q15)
                                                                                                                       have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                                                                                                                       have q30 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q4 q26 1 q15 11 rfl rfl) _ _ q27
                                                                                                                         (Tropic.Step.cost_lb q4 q15) q25 q29
                                                                                                                       have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q15 _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl)
                                                                                                                         (@Tropic.Mag.rightMark q4 _ _ q15 (@Tropic.Mag.rootMark q4 _))) _ q30
                                                                                                                       have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                                                                                                                         (@Tropic.spot_intro q4 _ 0 q19 11 rfl rfl))) _ q31
                                                                                                                       have q33 := @Iff.mp _ (¬Tropic.Cmp q4 q17 q15 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                                       have q34 := Tropic.checked q4 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                                                                                       have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q26 0 q19 11 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q4 q26 1 q15 11 rfl rfl) q33 q22 _ q32 q34
                                                                                                                       have q42 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have q44 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have q52 := Tropic.spot_intro q4 q26 5 (Q 509000000) 11 rfl rfl
                                                                                                                       have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q26 0 q19 11 rfl rfl) _ _ q52 q20 q22 _
                                                                                                                         (@Tropic.Mag.weak q4 q26 _ q21 _ _ q52 q19 _ (Tropic.spot_intro q4 q26 0 q19 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                                                                                         (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rightMark q4 _ q17 q21 (Tropic.Mag.leftMark _ _ _ _ q28)))
                                                                                                                         (@Tropic.checked q4 q26 _ 11 rfl (@Eq.refl Bool true))
                                                                                                                       let q56 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q15 1 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                                                                                         (Tropic.X.NF.setup q4))
                                                                                                                       have q58 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                       have q59 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                       have q60 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q9
                                                                                                                       have q61 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q9 (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                                                                                         (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q56) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q56)
                                                                                                                         (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q9 q59 q60
                                                                                                                       have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q6 q15) (Tropic.X.NF.atom q4 q6)
                                                                                                                         (Tropic.X.NF.atom q4 q15) q61
                                                                                                                       have q63 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q6 q15) (@QN_cast _))
                                                                                                                       have q64 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                                                                                                       have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q44 q59 q64
                                                                                                                       have q66 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q62 q63) q65
                                                                                                                       have q67 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                                                                                         (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q8)
                                                                                                                       have q68 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q59 q67
                                                                                                                       have q74 := fun (q1 : ¬Scale.Mod polish (hintCast rawRad)) => have q39 := (fun (q36 : ¬Tropic.Cmp q4 q17 q7 q6) =>
                                                                                                                         have q37 := (Tropic.X.D.small q4 false q7 false q6 q9 (Tropic.X.NF.atom q4 q6) q36 :);
                                                                                                                         (@Tropic.Step.cmp_z.{0} q4 q21 q7 q19 q1 (Tropic.X.D.donePos q4 false q7 q9 q37 q14) :) :);
                                                                                                                         have q40 := (Tropic.Mag.weak q4 q26 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q17 q21) q15) q17 q7 (Tropic.Pack.spot
                                                                                                                         (Nat.pow 11 3)) (Tropic.spot_intro q4 q26 3 q7 11 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 11 4))
                                                                                                                         (Tropic.spot_intro q4 q26 4 q6 11 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z q4 q21 q7 q19 q1) q29 :);
                                                                                                                         have q47 := (fun (q41 : Tropic.Good q4 false false q6) => have q43 := (Tropic.X.D.good q4 true q7 true q6 q9
                                                                                                                         (Tropic.X.NF.atom q4 q6) (Tropic.Step.of_zero q4 q6 true q41) :); have q45 := (Tropic.X.D.negate q4 true q7 q9
                                                                                                                         (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q8) q43 q44 :);
                                                                                                                         have q46 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q10 q14)
                                                                                                                         (Tropic.X.D.doneNeg _ _ _ _ _ q45 q14 q42) :); (Tropic.Step.cmp_z q4 q21 q7 q19 q1 q46 :) :); have q55 := (fun
                                                                                                                         (q16 : Tropic.Cmp q4 q17 q6 q15) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                         (Tropic.spot_intro q4 q26 4 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q26 1 q15 11 rfl rfl) q16 q47 q29 :);
                                                                                                                         have q49 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q40 _ q48) :); have q50 := (Tropic.Mag.plus _ _ _ _
                                                                                                                         (@Tropic.Mag.plus q4 q26 _ _ (@Tropic.Mag.ofUnit q4 q26 _ _ (@Tropic.Mag.ofOne q4 q26 _
                                                                                                                         (Tropic.spot_intro q4 q26 0 q19 11 rfl rfl))) _ (@Tropic.Mag.marked q4 q26 _ q15 _ q27
                                                                                                                         (@Tropic.Mag.rightMark q4 _ _ q15 q28))) _ q49 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                         (Tropic.spot_intro q4 q26 0 q19 11 rfl rfl) _ _ (Tropic.spot_intro q4 q26 3 q7 11 rfl rfl) q1 q22 _ q50
                                                                                                                         (@Tropic.checked q4 q26 _ 11 rfl (@Eq.refl Bool true)) :); have q54 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                         (Tropic.Mag.joinOut _ _ _ _ q35 q51) q53 :); (Tropic.Mag.finish _ _ q54 :) :);
                                                                                                                         have q57 := (Tropic.X.D.small q4 true q6 true q15 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4)
                                                                                                                         (⟨1, 0, 0⟩) q56) (Tropic.X.NF.atom q4 q15) q55 :); have q69 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                                                         (Tropic.X.D.negate _ _ _ _ _ q57 q58) q66 q68 :); have q70 := (Tropic.X.D.doneNeg _ _ _ _ _ q69
                                                                                                                         (Tropic.X.NF.atom q4 q6) q42 :); have q71 := (Tropic.X.D.good q4 true q7 true q6 q9 (Tropic.X.NF.atom q4 q6) q70 :);
                                                                                                                         have q72 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q71 q44) q14 q42 :);
                                                                                                                         have q73 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q10 q14) q72 :);
                                                                                                                         (Tropic.Step.cmp_z q4 q21 q7 q19 q1 q73 :)
                                                                                                                       exact Classical.byContradiction q74)) A.glass
  obtain ⟨ev,ac⟩ := mark.transfer A w
  exact Deck.play fields (store.project A big) size r
    (first.cast A.glass w cost) ev ac b

end OAI.NumberTheory.RankCircuits.XTR.Player
