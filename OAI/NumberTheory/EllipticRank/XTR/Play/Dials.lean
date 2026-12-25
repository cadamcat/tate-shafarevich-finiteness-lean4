-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec
public import OAI.NumberTheory.EllipticRank.XTR.Output
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

class Deep (G : Scale) : Prop where
  high : ledgerD ≤ G

theorem tall {G : Scale} [Deep G] : Q 510000000 ≼ₐ[G.v] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Q 510000000
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q7 := fun (q3 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q2 true q3)
   let q8 := Tropic.Step.one q5
   have q9 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q2 q8 (@And.right _ _ (@QS_cmp _)) q7
   let q10 := Tropic.Step.cost q5 (Scale.v ledgerD)
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q8) fun h => Scale.v ledgerD)) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 (Scale.v ledgerD))) }) 1 q8 11 rfl rfl
   have q13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q12)
   have q15 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q8 _ q12 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q8) fun h => Scale.v ledgerD)) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 (Scale.v ledgerD))) }) 2 (Scale.v ledgerD) 11 rfl rfl
   have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q8) fun h => Scale.v ledgerD)) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 (Scale.v ledgerD))) }) 5 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 11 rfl rfl
   have q18 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
   have q21 := fun (q14 : ¬Tropic.Promo q5 true q8 (Scale.v ledgerD)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q14) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q17 q18) :);
     (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q8) fun h => Scale.v ledgerD)) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => 2) fun h =>
        Tropic.Op.sub q5 2 (Scale.v ledgerD))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 1 (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q22 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q21)
   let q23 := Tropic.Step.two q5
   have q24 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q12 (@Deep.high _ qi1) (Tropic.Step.cmp_link _ q23 _ _ q22 q9) (Tropic.Mag.rootMark q5 (Scale.v G))
   have q28 := fun (q26 : Tropic.Good q5 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q26)
   have q30 := Tropic.Mag.ofUnit q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q8) fun h => Scale.v ledgerD)) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 (Scale.v ledgerD))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q13
   have q38 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q8) fun h => Scale.v ledgerD)) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 (Scale.v ledgerD))) }) 3 q2 11 rfl rfl
   have q40 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q8) fun h => Scale.v ledgerD)) (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => 2) fun h =>
     Tropic.Op.sub q5 2 (Scale.v ledgerD))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
   have q42 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q34 := (fun (q25 : Tropic.Cmp q5 q23 q10 q8) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q10 11 rfl rfl) _ _ q12 q25 q28 (Tropic.Mag.twoMark q5
     (Scale.v G)) :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q30 _ q29) (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) _ _ q12 (@And.right _ _ (@QS_cmp _)) q7 q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) q1 q9 _ q32
     (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Mag.weak _ _ _ q23 _ _ (@Tropic.spot_intro q5 _ 0 q10 11 rfl rfl) _ _ q16 (Tropic.Step.cost_ub _ _ q34) q28 (Tropic.Mag.twoMark q5
     (Scale.v G)) :); have q36 := (Tropic.Mag.plus _ _ _ _ q24 _ q35 :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q30 _ q36) (@Tropic.checked q5 _ _ 11 rfl rfl) :);
     have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q12 (And.right (QS_cmp 510000000)) q7 q37 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q38 q1 q9 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :)
   exact Classical.byContradiction q42)

/-- Main beam precision. `peak` within an HX. -/
abbrev polish := QS 509000000
variable (G : Scale)
abbrev peak := G.res polish.v
/-- Certificate accuracy (within an HX). -/
abbrev aim := G.res accuracy.v

/-- Signal cost scale. -/
abbrev price := G.res locPrice.v

/- Bank model, in increasing order -/

/-- Limit when seeking an empirical variance band. -/
abbrev catchMax := Q 502000000
/-- Temperature denominator and cutoff (also scale for choosing a variance band). -/
abbrev δ := Q 503500000
abbrev δz : ℤˢ := ↑(QN 503500000)
/-- Truncate here in empirical second moment. -/
abbrev clip := Q 504000000
abbrev clipZ : ℤˢ := ↑(QN 504000000)
/-- Replicas per bit. -/
abbrev J := QN 505000000
/-- Number of bits per bank. -/
abbrev N := QN 506000000
/-- Score units for base waves (`Deck.base` cooled by K⁻¹). -/
abbrev K := Q 507000000
abbrev Kz : ℤˢ := ↑(QN 507000000)

abbrev jGoal := G.res (Q 505000000)
abbrev nGoal := G.res (Q 506000000)
abbrev dGoal := G.res δ

abbrev rawRad : ℤˢ := ↑(QN 507100000)
abbrev atomRad : ℤˢ := ↑(QN 507200000)
abbrev pathRad : ℤˢ := ↑(QN 507300000)
abbrev maxRad : ℤˢ := ↑(QN 507400000)


abbrev Bank := HFin N
/-- Two banks, active (`live`) and reserve (`spare`). -/
abbrev Pairing := Bit ×ᵢ Bank
abbrev Reads := HFinset Pairing

example [Deep G] : G.res N ≼ₐ[nGoal G] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                let q2 : (Hy ℝ) := hnatCast N
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := Tropic.Step.one q5
                                                have q7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
                                                let q8 := Q 506000000
                                                have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                                                have q10 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                let q11 := Scale.R.val (Scale.res G q8)
                                                let q12 := Scale.R.val (Scale.res G q2)
                                                let q13 := q2 - q12
                                                let q14 := q8 - q11
                                                let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q6) (Tropic.fork q5 2 (fun h => q12) (Tropic.fork q5 3
                                                                                   (fun h => Tropic.Op.sub q5 q2 q8) fun h => q8))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q2) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q11)
                                                  fun h => q11)) (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => Q 510000000) fun h => Tropic.Step.cost q5 q8))) }
                                                have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
                                                have q17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q11) _ q16
                                                have q18 := Tropic.spot_intro q5 q15 6 (Tropic.Step.cost q5 q11) 11 rfl rfl
                                                have q19 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
                                                have q20 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q19)
                                                have q25 := Tropic.spot_intro q5 q15 9 (Q 510000000) 11 rfl rfl
                                                have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ q25 q9 q10 _ (@Tropic.Mag.weak q5 q15 _ _ _ _ q25 q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
                                                  (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) (@Tropic.checked q5 q15 _ 11 rfl rfl)
                                                have q29 := fun (q27 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.of_zero q5 q8 true q27)
                                                let q30 := Tropic.Step.two q5
                                                have q31 := Tropic.spot_intro q5 q15 10 (Tropic.Step.cost q5 q8) 11 rfl rfl
                                                have q32 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                                have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q5 q8) q29 q32
                                                have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q15 _ q8 _ (@Tropic.spot_intro q5 q15 10 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) _ q33
                                                have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q16) _ q34
                                                have q38 := fun (q24 : ¬Tropic.Cmp q5 (Scale.v G) q8 q6) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q24 q10 _ q35 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q36) :)
                                                have q39 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q38)
                                                have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q39
                                                have q42 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@Q_large _))) q10
                                                have q45 := fun (q23 : Tropic.Promo q5 true q8 q14) => have q41 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q29 :); have q43 := (Tropic.Mag.weak _ _ _ q30 _ _
                                                  (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 8 q14 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q29 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                  have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 8 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q40 q41 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43)
                                                  (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :)
                                                have q46 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 8 q14 11 rfl rfl) q45
                                                have q50 := fun (q21 : ¬Tropic.Promo q5 true q8 q11) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 7 q11 11 rfl rfl) q21 :); have q47 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q8 _
                                                  (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 8 q14 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 7 q11 11 rfl rfl) q8 _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl)
                                                  (@Tropic.Op.subRow q5 q8 q11))) _ q47 :); (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 11 8))))) q48 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _
                                                  (@Q_large _))) :)
                                                have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
                                                have q52 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
                                                have q53 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 7 q11 11 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_link _ q30 _ _ q51 q29) q52
                                                have q56 := Tropic.spot_intro q5 q15 3 (Tropic.Op.sub q5 q2 q8) 11 rfl rfl
                                                have q57 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q8) (@QN_cast _))
                                                have q62 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ q56 q8 _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q2 _
                                                  (Tropic.spot_intro q5 q15 5 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q8)))
                                                have q64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q8) (@QN_cast _))
                                                have q67 := fun (q61 : ¬Tropic.Cmp q5 q30 q8 q2) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 5 q2 11 rfl rfl) q61 :); have q65 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q63 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q56 q64) :);
                                                  (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5
                                                  (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))) :)
                                                have q70 := fun (q60 : Tropic.Good q5 true true q2) => have q68 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 506000000)) q60 :);
                                                  (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q29 q68 :)
                                                have q72 := fun (q54 : ¬Tropic.Cmp q5 q30 q2 q8) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q56 q57) :);
                                                  have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 3 _ 11 rfl rfl) q8 _
                                                  (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 5 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q8))) _ q58 :);
                                                  (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q15 5 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q59 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) q70 :)
                                                have q73 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q29
                                                have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) (Classical.byContradiction q72) q73 q52
                                                have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q15 _ q30 q8 _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 7 q11 11 rfl rfl) q51 q29 q52) _ q74
                                                have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q20) _ (Tropic.Mag.plus _ _ _ _ q53 _ q75)
                                                have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q13 _ (@Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) q12 _
                                                  (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 5 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q12))) _ (@Tropic.Lin.radd q5 q15 _ _ q56 q8 _
                                                  (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 5 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q8))
                                                have q88 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rootMark q5 q11)
                                                have q89 := Tropic.Mag.ofUnit _ _ q11 _ q16
                                                have q97 := Tropic.Lin.ofGood _ _ false q12 true _ _ q56 (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q8) (@QN_cast _))
                                                have q103 := fun (q1 : ¬Grow (nGoal G) (Scale.res G q2) 1) => have q79 := (fun (q78 : Tropic.Cmp q5 q11 q12 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q78) :);
                                                  have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q79 q10 _ (@Tropic.Mag.weak q5 q15 _ _ q12 _
                                                  (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_z q5 q11 q12 q6 q79) (@Tropic.Mag.leftMark q5 _ _ q11 q19))
                                                  (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q82 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 q2 11 rfl rfl) q3 q10 _ q76 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                  (Tropic.Mag.joinOut _ _ _ _ q77 q80) :) :); have q83 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q82) :); have q84 := (@Iff.mp _ (¬Tropic.Cmp q5
                                                  (Scale.v G) q6 q13) (@Iff.refl _) q83 :); have q93 := (fun (q87 : Tropic.Cmp q5 q30 q12 q8) => have q90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q15 q11 q30 q11 _
                                                  (Tropic.spot_intro q5 q15 7 q11 11 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_link _ q30 _ _ q51 q29) (@Tropic.Mag.twoMark q5 q11)) _ (@Tropic.Mag.plus q5 q15 q11 _
                                                  (@Tropic.Mag.weak q5 q15 q11 q30 q12 _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q8 _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q87 (@Tropic.Step.cmp_z q5 q11 q12 q6 q79)
                                                  (@Tropic.Mag.twoMark q5 q11)) _ (@Tropic.Mag.weak q5 q15 q11 q30 q8 _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 7 q11 11 rfl rfl) q51 q29
                                                  (@Tropic.Mag.twoMark q5 q11))) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q89 _ q88) _ q90 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q79 q10 _ q91 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :);
                                                  have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 4 q8 11 rfl rfl) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q86)
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q94 :); have q100 := (fun (q85 : ¬Tropic.Cmp q5 q30 q12 q13) => have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                  (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) q85 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q97 :);
                                                  (Tropic.Lin.finish q5 q15 false q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q98) 0
                                                  (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q79) :) :); have q101 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) (Tropic.Step.cmp_z _ _ _ _ q79) :);
                                                  have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q84 q101 _ (@Tropic.Mag.plus q5 q15 _ _
                                                  (@Tropic.Mag.strong q5 q15 _ q11 q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q79 q10) _ (@Tropic.Mag.weak q5 q15 _ q30 q12 _
                                                  (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 0 q13 11 rfl rfl) (Classical.byContradiction q100) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q5
                                                  (Scale.v G)))) (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :)
                                                exact Classical.byContradiction q103)

scoped instance [Deep G] : G.Small Bank := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1
                                                                 let q2 : (Hy ℝ) := hnatCast N
                                                                 have q3 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 let q6 := Q 506000000
                                                                 let q7 := Tropic.Step.one q5
                                                                 have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                                                                 have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                 have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                       (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 0 q7 9 rfl rfl
                                                                 have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q6) _ (Tropic.Mag.ofOne _ _ _ q10)
                                                                 have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                       (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 2
                                                                   (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                                 have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                                                                 have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
                                                                 have q17 := fun (q15 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                   (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q15)
                                                                 let q18 := Tropic.Step.two q5
                                                                 have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                       (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 3 q6 9 rfl rfl
                                                                 have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                                                                 have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q5 q6) q17 q20
                                                                 have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                       (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 5
                                                                   (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                                                                 have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
                                                                 have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                       (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 1 q2 9 rfl rfl
                                                                 have q35 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                    (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                 have q38 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                                   (QN 506000000)) q27 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q22 : ¬Tropic.Cmp q5 q18 q2 q6) => have q25 := (Tropic.Lin.plus _ _ _ _
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                                                   (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                                                                   (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q6 _ q19 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5
                                                                   ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6)
                                                                   (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl)
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0
                                                                   (@Tropic.checked q5 _ _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q19 (Classical.byContradiction q31)
                                                                   (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) q20 :); have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _ (Tropic.Mag.plus _ _ _ _ q21 _ q32) :);
                                                                   have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q34 q1 q9 _ q33 q35 :); have q37 := (Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q5 _ _ q6 q7 _ q10 _ _
                                                                   (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 _ q10 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                   (@Tropic.Mag.leftMark q5 _ _ q6 q13)) (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q37 :)
                                                                 exact Classical.byContradiction q38))
scoped instance : Nonempty Bank := by
  have : 0 < N := by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      let q4 := Q 506000000
                      let q5 : (Hy ℝ) := hnatCast (QN 506000000)
                      have q9 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                      have q10 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                      have q11 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q9 rfl q10
                      have q12 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5
                        (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                      have q13 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q5 (hnatCast 0)) (Tropic.X.NF.atom q3 q5) q11 q12
                      have q15 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                        (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q19 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q20 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5
                        (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                      have q21 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q19 q20
                      have q22 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q5 q4) (Tropic.X.NF.atom q3 q5) (Tropic.X.NF.atom q3 q4) q21
                      have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q4) (@QN_cast _))
                      have q24 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4
                        (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                      have q25 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q16 q24
                      have q29 := fun (q1 : ¬0 < N) => have q8 := (fun (q6 : ¬Tropic.Good q3 true true (Tropic.Op.sub q3 q5 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q3 _ _ _ _) q6) :);
                        have q14 := (Tropic.X.D.good _ _ q5 _ _ _ q13 (Classical.byContradiction q8) :); have q17 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q14 q15) (Tropic.X.NF.atom q3 q5) q16 :);
                        have q18 := (Tropic.X.D.good q3 true q4 true q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1)
                        (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q5) q17 :); have q26 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q18 q15)
                        (Tropic.X.D.good _ _ q4 _ _ _ q22 q23) q25 :); have q27 := (Tropic.X.D.doneNeg _ _ _ _ _ q26 (Tropic.X.NF.atom q3 q4) q19 :);
                        (@Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@Q_large _)) q27 :)
                      exact Classical.byContradiction q29)
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → Nonempty (Fin capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 (QN 506000000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty Bank _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ this _ q6 q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear this; intro capture this)
  exact Fin.pos_iff_nonempty.mp this

def live : Bit := std false
def spare : Bit := std true

def plus : Bit := std false
def minus : Bit := std true
def rev (s : Bit) : Bit := Transfer.Prog.read ((_ : PUnit.{1}) × Bool) (fun ρ => Bool) (fun ρ => !(delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Bool) Bit Transfer.Prog.empty s) Bit (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ s _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Bit _ q4 (@Transfer.tr_std q1 Type Bool) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q6 :)
                                exact Transfer.doneClose _ _ q8))
@[simp] theorem rev_rev (s) : rev (rev s) = s := by (suffices q0 : ∀ (s : Bool), (!!s) = s from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Bool) (q6 : Rep q4 (rev s) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _
                                                          (rev s) _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Bit _ q7 (@Transfer.tr_std q4 Type Bool) :);
                                                          (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Bool) q9 :)
                                                        have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Bool) (q14 : Rep q12 s q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Bool) Bit _ s _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Bit _ q15 (@Transfer.tr_std q12 Type Bool) :);
                                                          (Transfer.doneBase q12 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Bool) q17 :)
                                                        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 s q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ s _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Bool) Bit _ (rev s) _ (fun i => !q2 i) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q22 :);
                                                          have q25 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (rev (rev s)) _ _ _ q23 q3) (fun (q24 : ShelfModel.Sample) => q0 (q2 q24)) :); (Transfer.doneBase q1 _ q25 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q26 :)
                                                        exact Transfer.doneClose _ _ q28); clear s; intro s); simp
@[simp] theorem rev_plus : rev plus = minus := by (suffices q0 : (!false) = true from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 plus q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ plus _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Bit _ q4 (@Transfer.tr_std q1 Type Bool) :);
                                                        (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q6 :)
                                                      have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                      have q10 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                      have q11 := Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ plus _ (fun i => false) q9 q10
                                                      have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q11
                                                      have q13 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                      exact Transfer.finish _ _ (Transfer.tr_eq _ _ (rev plus) minus _ _ q12 q13) (fun (q14 : ShelfModel.Sample) => q0))); rfl
@[simp] theorem rev_minus : rev minus = plus := by (suffices q0 : (!true) = false from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 minus q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Bool) Bit _ minus _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Bool) (fun ρ => !ρ.2) _ Bit _ q4 (@Transfer.tr_std q1 Type Bool) :);
                                                         (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q6 :)
                                                       have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                       have q10 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                       have q11 := Transfer.Prog.models_push _ (fun ρ => Bool) Bit _ minus _ (fun i => true) q9 q10
                                                       have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q11
                                                       have q13 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                       exact Transfer.finish _ _ (Transfer.tr_eq _ _ (rev minus) plus _ _ q12 q13) (fun (q14 : ShelfModel.Sample) => q0))); rfl
@[simp] theorem signs_ne : plus ≠ minus := by (suffices q0 : ¬false = true from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                  have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                  have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ plus minus _ _ q1 q2)
                                                  exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide
@[simp] theorem minus_ne : minus ≠ plus := signs_ne.symm
theorem signs (s : Bit) : s = plus ∨ s = minus := by (suffices q0 : ∀ (s : Bool), s = false ∨ s = true from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 s q2) => have q4 := (Transfer.tr_eq _ _ _ plus _ _ q3
                                                           (@Transfer.tr_std q1 Bool false) :); have q5 := (Transfer.tr_eq _ _ _ minus _ _ q3 (@Transfer.tr_std q1 Bool true) :); have q7 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q4 q5)
                                                           (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q8 :)
                                                         exact Transfer.doneClose _ _ q10); clear s; intro s); cases s <;> simp
@[simp] theorem sides_ne : live ≠ spare := by (suffices q0 : ¬false = true from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                  have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                  have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ live spare _ _ q1 q2)
                                                  exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide
@[simp] theorem spare_ne : spare ≠ live := sides_ne.symm
theorem sides (s : Bit) : s = live ∨ s = spare := by (suffices q0 : ∀ (s : Bool), s = false ∨ s = true from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 s q2) => have q4 := (Transfer.tr_eq _ _ _ live _ _ q3
                                                           (@Transfer.tr_std q1 Bool false) :); have q5 := (Transfer.tr_eq _ _ _ spare _ _ q3 (@Transfer.tr_std q1 Bool true) :); have q7 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q4 q5)
                                                           (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q8 :)
                                                         exact Transfer.doneClose _ _ q10); clear s; intro s); cases s <;> simp

end OAI.NumberTheory.RankCircuits.XTR.Player
