-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Fits
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Project
public import OAI.NumberTheory.EllipticRank.XTR.Stack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Dither

def tilt (G : Scale) [Deep G] : Tilt G :=
  ⟨QN 509800000,by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q2 : (Hy ℝ) := hnatCast (QN 509800000)
                    have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509800000) 510000000 rfl
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    let q6 := Q 509800000
                    let q7 := Tropic.Step.one q5
                    have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                    have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                    have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                      (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 0 q7 9 rfl rfl
                    have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q6) _ (Tropic.Mag.ofOne _ _ _ q10)
                    have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                      (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                    have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                    have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
                    have q17 := fun (q15 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q15)
                    let q18 := Tropic.Step.two q5
                    have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                      (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 3 q6 9 rfl rfl
                    have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                    have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q5 q6) q17 q20
                    have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                      (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                    have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
                    have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                      (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 1 q2 9 rfl rfl
                    have q35 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                      (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                    have q38 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509800000)) q27 :); (Tropic.Step.cmp_z q5
                      (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q22 : ¬Tropic.Cmp q5 q18 q2 q6) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
                      (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q6 _ q19 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5
                      ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h =>
                      Tropic.Op.sub q5 q2 q6)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5))
                      (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0
                      (@Tropic.checked q5 _ _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q19 (Classical.byContradiction q31) (Tropic.Step.cmp_z q5
                      (Scale.v G) q2 q7 q1) q20 :); have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _ (Tropic.Mag.plus _ _ _ _ q21 _ q32) :);
                      have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q34 q1 q9 _ q33 q35 :); have q37 := (Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q5 _ _ q6 q7 _ q10 _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q8 q9 _
                      (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 _ q10 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ _ q6 q13)) (@Tropic.checked q5 _ _ 9 rfl rfl)) :);
                      (Tropic.Mag.finish _ _ q37 :)
                    exact Classical.byContradiction q38),by (set_option backward.isDefEq.respectTransparency false in
                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                             let q4 := Q 509800000
                                                             let q5 : (Hy ℝ) := hnatCast (QN 509800000)
                                                             let q6 := Tropic.Step.one q3
                                                             have q7 := Tropic.Op.aliasEq q3 (hnatCast 1) q6 Cash.NSARules.nat_one
                                                             have q8 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))
                                                             have q9 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                             have q10 := Tropic.X.NF.scale q3 q6 (hnatCast 1) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                               (Tropic.X.NF.setup q3))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                               (Tropic.X.NF.setup q3))) 0 1 0 0 rfl q7 (Tropic.X.NF.one q3) q9
                                                             have q11 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El
                                                               (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                                             have q12 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps
                                                               (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q13 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q12 q11
                                                             have q14 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast 1) q5) q10 (Tropic.X.NF.atom q3 q5) q13
                                                             have q15 := Tropic.Op.subRow q3 (Tropic.Op.sub q3 (hnatCast 1) q5) q6
                                                             have q16 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                                                               (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                               (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                                             have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ q15 q14 (Tropic.X.NF.one q3) q16
                                                             have q18 := Tropic.X.Map.gap q3 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal 1 (QN 509800000) rfl
                                                             have q25 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps
                                                               (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q26 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps
                                                               (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q27 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                                                               (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                                             have q28 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q26 q27
                                                             have q29 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q5 q4) (Tropic.X.NF.atom q3 q5) (Tropic.X.NF.atom q3 q4) q28
                                                             have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q4) (@QN_cast _))
                                                             have q31 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                                                               (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                                             have q32 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q12 q31
                                                             have q36 := fun (q1 : ¬1 ≤ QN 509800000) => have q21 := (fun (q19 : Tropic.Good q3 true true (Tropic.Op.sub q3 (hnatCast 1) q5)) => q1 (@Iff.mpr _ _
                                                               (@Tropic.X.Map.weak q3 _ _ _ _) q19) :); have q22 := (Tropic.X.D.good _ true q5 false _ _ q17 (Tropic.X.Gap.pos _ _ q18 q21) :); have q23 := (Tropic.X.D.doneNeg _ _ _ _ _ q22
                                                               (Tropic.X.NF.atom q3 q5) q12 :); have q24 := (Tropic.X.D.good q3 true q4 true q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                               (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q5) q23 :);
                                                               have q33 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q24 q25) (Tropic.X.D.good _ _ q4 _ _ _ q29 q30) q32 :); have q34 := (Tropic.X.D.doneNeg _ _ _ _ _ q33
                                                               (Tropic.X.NF.atom q3 q4) q26 :); (@Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@Q_large _)) q34 :)
                                                             exact Classical.byContradiction q36)⟩

theorem tilt_B :
    (tilt G).B = G.res (Q 509800000) := rfl

theorem col : pound.Mod (hcard (tilt G).Col) := by
  rw [hcard_hFin]; dsimp [tilt,Tilt.m]; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := QN 509800000
                                         let q3 := q2 * q2
                                         let q4 := q2 + q3
                                         let q5 : (Hy ℝ) := hnatCast (2 * q4)
                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                         let q9 := Slack 692000000
                                         let q10 := Tropic.Step.zero q8
                                         have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Slack_growth _))
                                           (Tropic.Step.of_zero q8 q9 true q6)
                                         let q13 := Tropic.Step.one q8
                                         have q14 := Tropic.Step.cmp_link q8 (Scale.v pound) q9 q13 (@And.right _ _ (@SlackS_cmp _)) q12
                                         let q15 : (Hy ℝ) := hnatCast q2
                                         let q16 := q15 * q15
                                         let q17 := Q 509800000
                                         let q18 : (Hy ℝ) := hnatCast q4
                                         have q19 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                               (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 2 (Tropic.Step.cost q8 (Q 509999999)) 21 rfl rfl
                                         let q20 := Tropic.Step.two q8
                                         have q21 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q20 q17) (Q 509999999)) (Scale.v pound))
                                         have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                         have q23 := @Nat.le_of_ble_eq_true (Nat.succ 509800000) 509999999 rfl
                                         have q24 := @Iff.mp _ (¬Tropic.Cmp q8 q17 (Q 509999999) q13) (@Iff.refl _) (Q_gap q23)
                                         have q25 := Tropic.Mag.weak _ _ _ q20 _ _ (@Tropic.spot_intro q8 _ 1 _ 21 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q8 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.leftMark q8 _ q20 q17
                                           (@Tropic.Mag.leftMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)))
                                         have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q22) _ q25
                                         have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q13 21 rfl rfl))) _ q26
                                         have q28 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                               (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 0 q13 21 rfl rfl
                                         have q29 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                               (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 1 (Q 509999999) 21 rfl rfl
                                         have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q20 (Q 509999999) q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                         have q31 := Tropic.checked q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                            (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) 21 rfl rfl
                                         have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q29 q30 q14 _ q27 q31
                                         have q33 := Tropic.Mag.joinOut _ _ _ _ q32 (@Tropic.Mag.forceOut q8 _ _ q17 q13 _ q28 _ _ q29 q24 q14 _ q27 q31)
                                         have q34 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 509999999) q9 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                         have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ (@Tropic.spot_intro q8 _ 3 q9 21 rfl rfl) q34 q14 _ (@Tropic.Mag.weak q8 _ _ _ q9 _ (@Tropic.spot_intro q8 _ 3 q9 21 rfl rfl) q13 _ q28
                                           (@And.right _ _ (@SlackS_cmp _)) q12 (@Tropic.Mag.rightMark q8 _ _ _ q21)) (@Tropic.checked q8 _ _ 21 rfl rfl)
                                         let q37 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                           (fixed ℝ)) (Tropic.X.NF.setup q8)))
                                         let q38 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El
                                           (fixed ℝ)) (Tropic.X.NF.setup q8)))
                                         have q39 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                                         have q40 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q15 _ _ _ 1 1 q39
                                         have q41 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                         have q42 := Tropic.X.NF.mul q8 q15 q15 q16 q37 q37 q38 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16) (Tropic.X.NF.atom q8 q15) (Tropic.X.NF.atom q8 q15) q41
                                         let q43 : (Hy ℝ) := hnatCast q3
                                         have q44 := Tropic.Op.aliasEq q8 q43 q16 (Cash.NSARules.nat_mul q2 q2)
                                         have q45 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8)))
                                         have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
                                         have q47 := Tropic.X.NF.scale q8 q16 q43 q38 q38 0 1 0 0 (@Eq.refl Bool true) q44 q42 q46
                                         have q48 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q37 q38
                                         let q49 := q15 + q43
                                         let q50 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q38 q37
                                         have q51 := Tropic.X.NF.add q8 q15 q43 q49 q37 q38 q50 rfl (Tropic.X.NF.atom q8 q15) q47 q48
                                         have q52 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q38 q37
                                         have q53 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8)))
                                         have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 (@Eq.refl Bool true)
                                         have q55 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q46 q54 q52
                                         have q56 := Tropic.X.NF.scale q8 q49 q18 q50 q50 0 1 0 0 rfl (@Tropic.Op.aliasEq q8 q18 _ (@Cash.NSARules.nat_add q2 q3)) q51 q55
                                         have q57 := Tropic.X.D.good q8 true q5 false q18 q50 q56 (trop_hnatCast q4)
                                         have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q45 rfl
                                         have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q53 rfl
                                         have q60 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre
                                           (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                         have q61 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q58 q59 q60
                                         have q62 := Tropic.Op.aliasEq q8 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ Tilt.Col._proof_1)
                                         have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q39 rfl
                                         let q64 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                                         have q65 := Tropic.X.NF.scale q8 q13 2 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) q64 0 2 1 0 rfl
                                           (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q63
                                         have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q39 rfl
                                         have q67 := Tropic.X.NF.scale q8 2 (hnatCast 2) q64 q64 0 1 0 0 rfl q62 q65 q66
                                         let q68 := hnatCast 2 * q18
                                         let q69 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre
                                           (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                         have q70 := Tropic.X.NF.mul q8 (hnatCast 2) q18 q68 q64 q50 q69 rfl q67 q56 q61
                                         have q71 := Tropic.Op.aliasEq q8 q5 q68 (Cash.NSARules.nat_mul 2 q4)
                                         have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q45 rfl
                                         have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q53 rfl
                                         have q74 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q72 q73 q60
                                         have q75 := Tropic.X.NF.scale q8 q68 q5 q69 q69 0 1 0 0 (@Eq.refl Bool true) q71 q70 q74
                                         have q76 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q57 q61) q75
                                         have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q28)) _ (@Tropic.Mag.marked q8 _ _ q17 _ (@Tropic.spot_intro q8 _ 7 _ 21 rfl rfl)
                                           (@Tropic.Mag.rightMark q8 _ q20 q17 (@Tropic.Mag.leftMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21))))
                                         have q81 := fun (q79 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q10 q17) (@And.left _ _ (@Q_large _))
                                           (Tropic.Step.of_zero q8 q17 true q79)
                                         have q82 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                               (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 8 q17 21 rfl rfl
                                         have q83 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                               (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 7 (Tropic.Step.cost q8 q17) 21 rfl rfl
                                         have q84 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21))
                                         have q85 := Tropic.Mag.weak _ _ _ q20 _ _ q82 _ _ q83 (Tropic.Step.cost_lb q8 q17) q81 q84
                                         have q91 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                               (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 4 q5 21 rfl rfl
                                         have q92 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                               (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 9 q18 21 rfl rfl
                                         have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q45 rfl
                                         have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q53 rfl
                                         have q98 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) (@Cash.Proof.pre
                                           (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                         have q99 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q96 q97 q98
                                         have q100 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                                         have q101 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q102 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q101 q102 q100
                                         have q113 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q114 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q115 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q37
                                         have q116 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q114 q115
                                         have q117 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 q17) (Tropic.X.NF.atom q8 q15) (Tropic.X.NF.atom q8 q17) q116
                                         have q118 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q15 q17) (@QN_cast _))
                                         have q119 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q120 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q119 q114 q100
                                         have q121 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q117 q118) q120
                                         have q122 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                         have q123 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q114 q122
                                         have q126 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q127 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                           (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                         have q129 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q130 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                           (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q131 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q129 q130 q100
                                         have q137 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                                (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 5 q15 21 rfl rfl
                                         have q138 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => Q 509999999) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                                (Q 509999999)) (Tropic.fork q8 3 (fun h => q9) fun h => q5))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h =>
                                           Tropic.Step.cost q8 q17) (Tropic.fork q8 8 (fun h => q17) fun h => q18))) }) 6 q16 21 rfl rfl
                                         have q141 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q8 _ _ q17 _ q83 (@Tropic.Mag.rightMark q8 _ q20 q17 (@Tropic.Mag.leftMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)))) 2
                                         have q149 := fun (q147 : ¬Tropic.Good q8 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q10 q17) (@And.left _ _ (@Q_large _))
                                           (Tropic.Step.sign_cover _ _ q147)
                                         let q150 := Tropic.Op.mul q8 q15 q17
                                         have q151 := Tropic.Step.prod_sign q8 q15 q17 q150 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q150) false false (Cash.NSARules.nat_nonneg q2) (Classical.byContradiction q149)
                                         have q161 := fun (q1 : ¬Scale.Mod pound q5) => have q90 := (fun (q86 : ¬Tropic.Cmp q8 q20 q5 q18) => have q87 := (Tropic.X.D.small q8 false q5 false q18 q50 q56 q86 :);
                                           have q88 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q87 q61) q75 :); (Tropic.Step.cmp_z q8 (Scale.v pound) q5 q13 q1 q88 :) :);
                                           have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q91 _ _ q92 (Classical.byContradiction q90) (Tropic.Step.cmp_z q8 (Scale.v pound) q5 q13 q1) q84 :); have q106 := (fun
                                           (q94 : Tropic.Good q8 false false q18) => have q95 := (Tropic.X.D.good q8 true q5 true q18 q50 q56 (Tropic.Step.of_zero q8 q18 true q94) :); have q104 := (Tropic.X.D.doneNeg _ _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q95 q99) q75 q103 :); (Tropic.Step.cmp_z q8 (Scale.v pound) q5 q13 q1 (Tropic.Step.sign_zero _ _ q76 q104) :) :); have q111 := (fun
                                           (q77 : Tropic.Cmp q8 q20 q18 q17) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _ q92 _ _ q82 q77 q106 q84 :); have q108 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q93 _ q107) :);
                                           have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ (@Tropic.spot_intro q8 _ 4 q5 21 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q78 _ q108) (@Tropic.checked q8 _ _ 21 rfl
                                           (@Eq.refl Bool true)) :); have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q35) q109 :); (Tropic.Mag.finish _ _ q110 :) :);
                                           have q112 := (Tropic.X.D.small q8 true q18 true q17 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q17
                                           (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q17) q111 :); have q124 := (Tropic.X.D.plus _ _ _ _ _ _
                                           (Tropic.X.D.negate _ _ _ _ _ q112 q113) q121 q123 :); have q135 := (fun (q36 : ¬Tropic.Cmp q8 q20 q18 q16) => have q125 := (Tropic.X.D.small q8 true q18 true q16 q38 q42 q36 :);
                                           have q128 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q125 q126) q124 q127 :); have q132 := (Tropic.X.D.good q8 true q5 true q18 q50 q56
                                           (Tropic.X.D.doneNeg _ _ _ _ _ q128 q56 q131) :); have q133 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q132 q99) q75 q103 :); (Tropic.Step.cmp_z q8 (Scale.v pound) q5 q13 q1
                                           (Tropic.Step.sign_zero _ _ q76 q133) :) :); have q136 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q106 :); have q139 := (Tropic.Mag.ofMul _ _ _ _ q137 _ _ q137 _ _ q138
                                           (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16) q136 :); have q140 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q20 q17) (Q 509999999)) (Scale.v pound)) _ q139 :);
                                           have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q28)) _ (Tropic.Mag.plus _ _ _ _ q140 _ q141) :); have q146 := (fun
                                           (q144 : Tropic.Good q8 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q106 (Tropic.Step.prod_left q8 q15 q15 q16 rfl q144) :); have q155 := (fun
                                           (q143 : ¬Tropic.Cmp q8 q20 q15 q17) => have q152 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q8 _ q15 _ _ _ (@Tropic.X.D.negate q8 _ q15 _ _ (@Tropic.X.D.small q8 _ q15 _ q17 _
                                           (Tropic.X.NF.atom q8 q17) q143) q113) (@Tropic.X.D.negate q8 _ q15 _ _ (@Tropic.X.D.good q8 _ q15 _ _ _ q117 q118) q120) q123) (Tropic.X.NF.atom q8 q15) q130 :);
                                           have q153 := (Tropic.Step.prod_sign _ _ _ q150 rfl _ _ q152 (Classical.byContradiction q149) :); (Tropic.Step.prod_nz q8 q15 q17 q150 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q150) q146 q81
                                           (Tropic.Step.sign_zero _ _ q151 q153) :) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _ q137 _ _ q82 (Classical.byContradiction q155) q146 q84 :); have q157 := (Tropic.Mag.plus _ _ _ _
                                           (@Tropic.Mag.weak q8 _ _ q20 q18 _ q92 q16 _ q138 (Classical.byContradiction q135) q106 q84) _ (Tropic.Mag.times _ _ _ _ q156 2) :); have q158 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 _ _ _
                                           (@Tropic.Mag.times q8 _ _ _ q85 2) _ q93) _ q157 :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ (@Tropic.spot_intro q8 _ 4 q5 21 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q142 _ q158)
                                           (@Tropic.checked q8 _ _ 21 rfl (@Eq.refl Bool true)) :); have q160 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q35) q159 :); (Tropic.Mag.finish _ _ q160 :)
                                         exact Classical.byContradiction q161)

scoped instance : ledgerD.Small (tilt G).Col :=
  Scale.small_hFin (by dsimp [tilt,Tilt.m]; (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := QN 509800000
                                             let q3 := q2 * q2
                                             let q4 := q2 + q3
                                             let q5 : (Hy ℝ) := hnatCast (2 * q4)
                                             have q6 := @Nat.le_of_ble_eq_true (Nat.succ 509800000) 510000000 rfl
                                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                             let q9 := Q 509800000
                                             let q10 := Tropic.Step.one q8
                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Q 510000000) q10) (@Iff.refl _) (Q_gap q6)
                                             let q12 := Scale.v (QS 510000000)
                                             have q13 := Tropic.Step.cmp_link q8 q12 (Q 510000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                             let q14 : (Hy ℝ) := hnatCast q4
                                             let q15 : (Hy ℝ) := hnatCast q2
                                             let q16 := q15 * q15
                                             have q17 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9)
                                                                                   fun h => Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) 2
                                               (Tropic.Step.cost q8 q9) 21 rfl rfl
                                             let q18 := Tropic.Step.two q8
                                             have q19 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q18 q9) q12)
                                             have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                             have q23 := fun (q21 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q9) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.of_zero q8 q9 true q21)
                                             have q24 := Tropic.Mag.weak _ _ _ q18 _ _ (@Tropic.spot_intro q8 _ 1 q9 21 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q8 q9) q23 (@Tropic.Mag.leftMark q8 _ q18 q9 (Tropic.Mag.leftMark _ _ _ _ q19))
                                             have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q20) _ q24
                                             have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q10 21 rfl rfl))) _ q25
                                             have q27 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9)
                                                                                   fun h => Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) 0 q10 21 rfl rfl
                                             have q28 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9)
                                                                                   fun h => Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) 1 q9 21 rfl rfl
                                             have q29 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q9 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                             have q30 := Tropic.checked q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9) fun h =>
                                                                                Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) 21 rfl rfl
                                             have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q29 q13 _ q26 q30
                                             have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q8 _ 3 _ 21 rfl rfl) q11 q13 _ (@Tropic.Mag.weak q8 _ _ q12 _ _ (@Tropic.spot_intro q8 _ 3 _ 21 rfl rfl) q10 _ q27
                                               (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q8 _ _ q12 q19)) (@Tropic.checked q8 _ _ 21 rfl rfl)
                                             let q34 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                               (fixed ℝ)) (Tropic.X.NF.setup q8)))
                                             let q35 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El
                                               (fixed ℝ)) (Tropic.X.NF.setup q8)))
                                             have q36 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                                             have q37 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q15 _ _ _ 1 1 q36
                                             have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                             have q39 := Tropic.X.NF.mul q8 q15 q15 q16 q34 q34 q35 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16) (Tropic.X.NF.atom q8 q15) (Tropic.X.NF.atom q8 q15) q38
                                             let q40 : (Hy ℝ) := hnatCast q3
                                             have q41 := Tropic.Op.aliasEq q8 q40 q16 (Cash.NSARules.nat_mul q2 q2)
                                             have q42 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8)))
                                             have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
                                             have q44 := Tropic.X.NF.scale q8 q16 q40 q35 q35 0 1 0 0 (@Eq.refl Bool true) q41 q39 q43
                                             have q45 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q34 q35
                                             let q46 := q15 + q40
                                             let q47 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q35 q34
                                             have q48 := Tropic.X.NF.add q8 q15 q40 q46 q34 q35 q47 rfl (Tropic.X.NF.atom q8 q15) q44 q45
                                             have q49 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q35 q34
                                             have q50 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8)))
                                             have q51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 (@Eq.refl Bool true)
                                             have q52 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q43 q51 q49
                                             have q53 := Tropic.X.NF.scale q8 q46 q14 q47 q47 0 1 0 0 rfl (@Tropic.Op.aliasEq q8 q14 _ (@Cash.NSARules.nat_add q2 q3)) q48 q52
                                             have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
                                             have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q50 rfl
                                             have q57 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩)
                                               (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                             have q58 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q55 q56 q57
                                             have q59 := Tropic.Op.aliasEq q8 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ Tilt.Col._proof_1)
                                             have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q36 rfl
                                             let q61 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                                             have q62 := Tropic.X.NF.scale q8 q10 2 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) q61 0 2 1 0 rfl
                                               (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q60
                                             have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q36 rfl
                                             have q64 := Tropic.X.NF.scale q8 2 (hnatCast 2) q61 q61 0 1 0 0 rfl q59 q62 q63
                                             let q65 := hnatCast 2 * q14
                                             let q66 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩)
                                               (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                             have q67 := Tropic.X.NF.mul q8 (hnatCast 2) q14 q65 q61 q47 q66 rfl q64 q53 q58
                                             have q68 := Tropic.Op.aliasEq q8 q5 q65 (Cash.NSARules.nat_mul 2 q4)
                                             have q69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
                                             have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q50 rfl
                                             have q71 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q69 q70 q57
                                             have q72 := Tropic.X.NF.scale q8 q65 q5 q66 q66 0 1 0 0 (@Eq.refl Bool true) q68 q67 q71
                                             have q75 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9)
                                                                                   fun h => Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) 4 q5 21 rfl rfl
                                             have q76 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9)
                                                                                   fun h => Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) 5 q14 21 rfl rfl
                                             have q77 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                             have q80 := Tropic.X.D.good q8 true q5 false q14 q47 q53 (trop_hnatCast q4)
                                             have q81 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q80 q58) q72
                                             have q83 := Tropic.Mag.weak _ _ _ q18 _ _ q28 _ _ q17 (Tropic.Step.cost_lb q8 q9) q23 (@Tropic.Mag.leftMark q8 _ q18 q12 (@Tropic.Mag.leftMark q8 _ _ q9 (@Tropic.Mag.rootMark q8 _)))
                                             have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q9 _ q17 (@Tropic.Mag.rightMark q8 _ _ q9 (@Tropic.Mag.rootMark q8 _))) _ q83
                                             have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q27)) _ q84
                                             have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q29 q13 _ q85 q30
                                             have q88 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q89 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q34
                                             have q90 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q88 q89
                                             have q91 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 q9) (Tropic.X.NF.atom q8 q15) (Tropic.X.NF.atom q8 q9) q90
                                             have q92 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q15 q9) (@QN_cast _))
                                             have q94 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q95 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q96 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                             have q97 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q95 q96
                                             have q101 := fun (q87 : ¬Tropic.Cmp q8 q18 q9 q15) => have q93 := (Tropic.X.D.small q8 true q9 true q15 q34 (Tropic.X.NF.atom q8 q15) q87 :); have q98 := (Tropic.X.D.plus _ _ _ _ _ _
                                               (Tropic.X.D.negate _ _ _ _ _ q93 q94) (Tropic.X.D.good _ _ q9 _ _ _ q91 q92) q97 :); have q99 := (Tropic.X.D.doneNeg _ _ _ _ _ q98 (Tropic.X.NF.atom q8 q9) q88 :);
                                               (@Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q9) (@And.left _ _ (@Q_large _)) q99 :)
                                             have q102 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q23
                                             have q103 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9)
                                                                                    fun h => Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) 6 q15 21 rfl rfl
                                             have q104 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9)
                                                                                    fun h => Q 510000000)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q5) fun h => q14) (Tropic.fork q8 6 (fun h => q15) fun h => q16)) }) 7 q16 21 rfl rfl
                                             have q105 := Tropic.Mag.ofMul _ _ _ _ q103 _ _ q103 _ _ q104 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16) (Tropic.Step.prod_nz q8 q15 q15 q16 rfl q102 q102)
                                             have q106 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 q18 q12) q9) _ q105
                                             have q107 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q18 q12) q9)
                                             have q108 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q107)
                                             have q109 := Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.times _ _ _ _ q108 2)
                                             have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q27)) _ q109
                                             have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q42 rfl
                                             have q115 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q50 rfl
                                             have q116 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩)
                                               (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                             have q117 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q114 q115 q116
                                             have q118 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
                                             have q119 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have q120 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have q121 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q119 q120 q118
                                             have q129 := fun (q127 : ¬Tropic.Good q8 true false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q9) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.sign_cover _ _ q127)
                                             let q130 := Tropic.Op.mul q8 q15 q9
                                             have q131 := Tropic.Step.prod_sign q8 q15 q9 q130 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q130) false false (Cash.NSARules.nat_nonneg q2) (Classical.byContradiction q129)
                                             have q132 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q15 q9) (@QN_cast _))
                                             have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q94 q88 q118
                                             have q134 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q91 q132) q133
                                             have q135 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q137 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                             have q138 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q88 q137
                                             have q143 := fun (q126 : ¬Tropic.Cmp q8 q18 q15 q9) => have q136 := (Tropic.X.D.small q8 true q15 true q9 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
                                               (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q9) q126 :);
                                               have q139 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q136 q135) q134 q138 :); have q140 := (Tropic.X.D.doneNeg _ _ _ _ _ q139 (Tropic.X.NF.atom q8 q15) q95 :);
                                               have q141 := (Tropic.Step.prod_sign _ _ _ q130 rfl _ _ q140 (Classical.byContradiction q129) :);
                                               (Tropic.Step.prod_nz q8 q15 q9 q130 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q130) q102 q23 (Tropic.Step.sign_zero _ _ q131 q141) :)
                                             have q144 := Tropic.Mag.weak _ _ _ _ _ _ q103 _ _ q28 (Classical.byContradiction q143) q102 (@Tropic.Mag.leftMark q8 _ q18 q12 (@Tropic.Mag.leftMark q8 _ _ q9 q107))
                                             have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q8 _ 3 _ 21 rfl rfl) q11 q13 _ (@Tropic.Mag.weak q8 _ _ q12 _ _ (@Tropic.spot_intro q8 _ 3 _ 21 rfl rfl) q10 _ q27
                                               (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q8 _ q18 q12 (@Tropic.Mag.leftMark q8 _ _ q9 q107))) (@Tropic.checked q8 _ _ 21 rfl (@Eq.refl Bool true))
                                             have q152 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q154 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩)
                                               (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
                                             have q156 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                               (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q156 q95 q118
                                             have q167 := fun (q1 : ¬Scale.Mod ledgerD q5) => have q74 := (fun (q33 : ¬Tropic.Cmp q8 q18 q5 q14) => have q54 := (Tropic.X.D.small q8 false q5 false q14 q47 q53 q33 :);
                                               have q73 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q54 q58) q72 :); (Tropic.Step.cmp_z q8 q12 q5 q10 q1 q73 :) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q75 _ _ q76
                                               (Classical.byContradiction q74) (Tropic.Step.cmp_z q8 q12 q5 q10 q1) q77 :); have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 _ _ _ q83 2) _
                                               (@Tropic.Mag.weak q8 _ _ q18 q5 _ q75 q14 _ q76 (Classical.byContradiction q74) (Tropic.Step.cmp_z q8 q12 q5 q10 q1) (@Tropic.Mag.leftMark q8 _ q18 q12
                                               (@Tropic.Mag.leftMark q8 _ _ q9 q107))) :); have q124 := (fun (q112 : Tropic.Good q8 false false q14) => have q113 := (Tropic.X.D.good q8 true q5 true q14 q47 q53
                                               (Tropic.Step.of_zero q8 q14 true q112) :); have q122 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q113 q117) q72 q121 :); (Tropic.Step.cmp_z q8 q12 q5 q10 q1
                                               (Tropic.Step.sign_zero _ _ q81 q122) :) :); have q150 := (fun (q82 : Tropic.Cmp q8 q18 q14 q16) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ q104 q82 q124
                                               (@Tropic.Mag.leftMark q8 _ q18 q12 (@Tropic.Mag.leftMark q8 _ _ q9 q107)) :); have q145 := (Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.times _ _ _ _ q144 2) :);
                                               have q146 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q111 _ q145) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q75 q1 q13 _ q146 (@Tropic.checked q8 _ _ 21 rfl
                                               (@Eq.refl Bool true)) :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q147) q148 :); (Tropic.Mag.finish _ _ q149 :) :);
                                               have q151 := (Tropic.X.D.small q8 true q14 true q16 q35 q39 q150 :); have q161 := (fun (q79 : ¬Tropic.Cmp q8 q18 q14 q9) => have q153 := (Tropic.X.D.plus _ _ _ _ _ _
                                               (@Tropic.X.D.negate q8 _ q14 _ _ (@Tropic.X.D.small q8 _ q14 _ q9 _ (Tropic.X.NF.atom q8 q9) q79) q135) (@Tropic.X.D.negate q8 _ q14 _ _
                                               (@Tropic.X.D.good q8 _ q14 _ _ _ q91 q132) q133) q138 :); have q155 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q151 q152) q153 q154 :);
                                               have q158 := (Tropic.X.D.good q8 true q5 true q14 q47 q53 (Tropic.X.D.doneNeg _ _ _ _ _ q155 q53 q157) :); have q159 := (Tropic.X.D.doneNeg _ _ _ _ _
                                               (Tropic.X.D.scale _ _ _ _ _ _ _ _ q158 q117) q72 q121 :); (Tropic.Step.cmp_z q8 q12 q5 q10 q1 (Tropic.Step.sign_zero _ _ q81 q159) :) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ q28
                                               (Classical.byContradiction q161) q124 q77 :); have q163 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q78 _ q162) :); have q164 := (Tropic.Mag.plus _ _ _ _
                                               (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q27)) _ (Tropic.Mag.marked _ _ _ _ _ q17 q20)) _ q163 :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _
                                               (@Tropic.spot_intro q8 _ 4 q5 21 rfl rfl) q1 q13 _ q164 (@Tropic.checked q8 _ _ 21 rfl (@Eq.refl Bool true)) :); have q166 := (Tropic.Mag.joinOut _ _ _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q31 q32) q165 :); (Tropic.Mag.finish _ _ q166 :)
                                             exact Classical.byContradiction q167))

class Cloudy (I : NSA.Obj.{0}) : Prop where
  fits : Fits I

scoped instance {I : NSA.Obj.{0}} [Cloudy I] : Cloudy ((tilt G).Hand I) :=
  ⟨Cloudy.fits.arr col⟩

scoped instance {I : NSA.Obj.{0}} [Cloudy I] [HFinite I] :
    Testable ((tilt G).Hand I) := Cloudy.fits.test

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {s : Tray (room Ω pos)}

/-- Dither available given packing. -/
theorem screen [Cloudy Ω]
    (pack : s.Packed (peak G)) (big : (tilt G).B⁻¹ ≺ₐ[peak G] s.share) :
    Nonempty (Projector (peak G) s (tilt G)) := by
  have : Cloudy (Half Ω) := ⟨fits_bit.prod Cloudy.fits⟩
  have : Cloudy (Draw Ω) := ⟨Cloudy.fits.prod Cloudy.fits⟩
  have row : pound.Mod (hcard (tilt G).Row) := by
    rw [hcard_hFin]; dsimp [tilt,Tilt.m]; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := QN 509800000
                                           let q3 := q2 * q2
                                           let q4 : (Hy ℝ) := hnatCast (q2 + q3)
                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                           let q8 := Slack 692000000
                                           let q9 := Tropic.Step.zero q7
                                           have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Slack_growth _))
                                             (Tropic.Step.of_zero q7 q8 true q5)
                                           let q12 := Tropic.Step.one q7
                                           have q13 := Tropic.Step.cmp_link q7 (Scale.v pound) q8 q12 (@And.right _ _ (@SlackS_cmp _)) q11
                                           let q14 : (Hy ℝ) := hnatCast q2
                                           let q15 := q14 * q14
                                           let q16 := Q 509800000
                                           have q17 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                                 (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) 2 (Tropic.Step.cost q7 (Q 509999999)) 19 rfl rfl
                                           let q18 := Tropic.Step.two q7
                                           have q19 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q18 q16) (Q 509999999)) (Scale.v pound))
                                           have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                           have q21 := @Nat.le_of_ble_eq_true (Nat.succ 509800000) 509999999 rfl
                                           have q22 := @Iff.mp _ (¬Tropic.Cmp q7 q16 (Q 509999999) q12) (@Iff.refl _) (Q_gap q21)
                                           have q23 := Tropic.Mag.weak _ _ _ q18 _ _ (@Tropic.spot_intro q7 _ 1 _ 19 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q7 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.leftMark q7 _ q18 q16
                                             (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)))
                                           have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q20) _ q23
                                           have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q12 19 rfl rfl))) _ q24
                                           have q26 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                                 (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) 0 q12 19 rfl rfl
                                           have q27 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                                 (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) 1 (Q 509999999) 19 rfl rfl
                                           have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q18 (Q 509999999) q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                           have q29 := Tropic.checked q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                              (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 19 1))))))) 19 rfl rfl
                                           have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q27 q28 q13 _ q25 q29
                                           have q31 := Tropic.Mag.joinOut _ _ _ _ q30 (@Tropic.Mag.forceOut q7 _ _ q16 q12 _ q26 _ _ q27 q22 q13 _ q25 q29)
                                           have q32 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q8 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                           have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q7 _ 3 q8 19 rfl rfl) q32 q13 _ (@Tropic.Mag.weak q7 _ _ _ q8 _ (@Tropic.spot_intro q7 _ 3 q8 19 rfl rfl) q12 _ q26
                                             (@And.right _ _ (@SlackS_cmp _)) q11 (@Tropic.Mag.rightMark q7 _ _ _ q19)) (@Tropic.checked q7 _ _ 19 rfl rfl)
                                           let q35 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                             (fixed ℝ)) (Tropic.X.NF.setup q7)))
                                           let q36 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El
                                             (fixed ℝ)) (Tropic.X.NF.setup q7)))
                                           have q37 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                                           have q38 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q14 _ _ _ 1 1 q37
                                           have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                           have q40 := Tropic.X.NF.mul q7 q14 q14 q15 q35 q35 q36 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) (Tropic.X.NF.atom q7 q14) (Tropic.X.NF.atom q7 q14) q39
                                           have q41 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q26)) _ (@Tropic.Mag.marked q7 _ _ q16 _ (@Tropic.spot_intro q7 _ 7 _ 19 rfl rfl)
                                             (@Tropic.Mag.rightMark q7 _ q18 q16 (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19))))
                                           have q47 := fun (q45 : Tropic.Good q7 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q9 q16) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q7 q16 true q45)
                                           have q48 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                                 (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) 8 q16 19 rfl rfl
                                           have q49 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                                 (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) 7 (Tropic.Step.cost q7 q16) 19 rfl rfl
                                           have q50 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19))
                                           have q51 := Tropic.Mag.weak _ _ _ q18 _ _ q48 _ _ q49 (Tropic.Step.cost_lb q7 q16) q47 q50
                                           have q57 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q58 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q59 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q35
                                           have q60 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q58 q59
                                           have q61 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q14 q16) (Tropic.X.NF.atom q7 q14) (Tropic.X.NF.atom q7 q16) q60
                                           have q62 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q14 q16) (@QN_cast _))
                                           have q63 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
                                           have q64 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q64 q58 q63
                                           have q66 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q61 q62) q65
                                           have q67 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                                           have q68 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q58 q67
                                           have q70 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
                                             (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
                                           have q71 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q35 q36
                                           let q72 : (Hy ℝ) := hnatCast q3
                                           let q73 := q14 + q72
                                           let q74 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q36 q35
                                           have q75 := Tropic.Op.aliasEq q7 q72 q15 (Cash.NSARules.nat_mul q2 q2)
                                           have q76 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7)))
                                           have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 (@Eq.refl Bool true)
                                           have q78 := Tropic.X.NF.scale q7 q15 q72 q36 q36 0 1 0 0 (@Eq.refl Bool true) q75 q40 q77
                                           have q79 := Tropic.X.NF.add q7 q14 q72 q73 q35 q36 q74 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q73) (Tropic.X.NF.atom q7 q14) q78 q71
                                           have q80 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q36 q35
                                           have q81 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7)))
                                           have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
                                           have q83 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q77 q82 q80
                                           have q84 := Tropic.X.NF.scale q7 q73 q4 q74 q74 0 1 0 0 rfl (@Tropic.Op.aliasEq q7 q4 _ (@Cash.NSARules.nat_add q2 q3)) q79 q83
                                           have q85 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q86 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q14 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q85 q86 q63
                                           have q93 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                                 (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) 5 q14 19 rfl rfl
                                           have q94 := Tropic.spot_intro q7 ({ base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q12) fun h => Q 509999999) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7
                                                                                 (Q 509999999)) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => q14) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h =>
                                             Tropic.Step.cost q7 q16) fun h => q16))) }) 6 q15 19 rfl rfl
                                           have q97 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q7 _ _ q16 _ q49 (@Tropic.Mag.rightMark q7 _ q18 q16 (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)))) 2
                                           have q105 := fun (q103 : ¬Tropic.Good q7 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q9 q16) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.sign_cover _ _ q103)
                                           let q106 := Tropic.Op.mul q7 q14 q16
                                           have q107 := Tropic.Step.prod_sign q7 q14 q16 q106 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q106) false false (Cash.NSARules.nat_nonneg q2) (Classical.byContradiction q105)
                                           have q117 := fun (q1 : ¬Scale.Mod pound q4) => have q55 := (fun (q43 : Tropic.Cmp q7 q18 q4 q16) => have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.weak q7 _ _ q18 q4 _
                                             (@Tropic.spot_intro q7 _ 4 q4 19 rfl rfl) q16 _ q48 q43 (@Tropic.Step.cmp_z q7 _ q4 q12 q1) q50) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _
                                             (@Tropic.spot_intro q7 _ 4 q4 19 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q44 _ q52) (@Tropic.checked q7 _ _ 19 rfl rfl) :); have q54 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q31 q33) q53 :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.X.D.small q7 true q4 true q16 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)
                                             (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q16 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q16) q55 :);
                                             have q69 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q56 q57) q66 q68 :); have q91 := (fun (q34 : ¬Tropic.Cmp q7 q18 q4 q15) => have q42 := (Tropic.X.D.negate _ _ _ _ _
                                             (Tropic.X.D.small q7 true q4 true q15 q36 q40 q34) q41 :); have q88 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q42 q69 q70) q84 q87 :); have q89 := (Tropic.Step.sign_zero q7 q4
                                             (@trop_hnatCast _) q88 :); (Tropic.Step.cmp_z q7 (Scale.v pound) q4 q12 q1 q89 :) :); have q92 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q7
                                             (Scale.v pound) q4 q12 q1) :); have q95 := (Tropic.Mag.ofMul _ _ _ _ q93 _ _ q93 _ _ q94 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) q92 :); have q96 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7
                                             (Tropic.Mag.join q7 (Tropic.Mag.join q7 q18 q16) (Q 509999999)) (Scale.v pound)) _ q95 :); have q98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q26)) _
                                             (Tropic.Mag.plus _ _ _ _ q96 _ q97) :); have q102 := (fun (q100 : Tropic.Good q7 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q7
                                             (Scale.v pound) q4 q12 q1) (Tropic.Step.prod_left q7 q14 q14 q15 rfl q100) :); have q111 := (fun (q99 : ¬Tropic.Cmp q7 q18 q14 q16) => have q108 := (Tropic.X.D.doneNeg _ _ _ _ _
                                             (@Tropic.X.D.plus q7 _ q14 _ _ _ (@Tropic.X.D.negate q7 _ q14 _ _ (@Tropic.X.D.small q7 _ q14 _ q16 _ (Tropic.X.NF.atom q7 q16) q99) q57) (@Tropic.X.D.negate q7 _ q14 _ _
                                             (@Tropic.X.D.good q7 _ q14 _ _ _ q61 q62) q65) q68) (Tropic.X.NF.atom q7 q14) q86 :); have q109 := (Tropic.Step.prod_sign _ _ _ q106 rfl _ _ q108 (Classical.byContradiction q105) :);
                                             (Tropic.Step.prod_nz q7 q14 q16 q106 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q106) q102 q47 (Tropic.Step.sign_zero _ _ q107 q109) :) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _ q93 _ _ q48
                                             (Classical.byContradiction q111) q102 q50 :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ q18 q4 _ (@Tropic.spot_intro q7 _ 4 q4 19 rfl rfl) q15 _ q94
                                             (Classical.byContradiction q91) (Tropic.Step.cmp_z q7 (Scale.v pound) q4 q12 q1) q50) _ (Tropic.Mag.times _ _ _ _ q112 2) :); have q114 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.times q7 _ _ _ q51 2) _ q113 :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q7 _ 4 q4 19 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q98 _ q114)
                                             (@Tropic.checked q7 _ _ 19 rfl (@Eq.refl Bool true)) :); have q116 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q33) q115 :); (Tropic.Mag.finish _ _ q116 :)
                                           exact Classical.byContradiction q117)
  have : Testable (tilt G).Mat := ((fits_bit.arr row).arr col).test
  exact pack.project _ big

/-- Requirement on the fixed space (for vertical transport). -/
structure Solid (O V : C.Obj) : Prop where
  stack : Stack O V
  mass : ¬ledgerD.Tiny V.dim.val

theorem Solid.project {O} (h : Solid O V) (P : Projector (peak G) s (tilt G))
    (big : (tilt G).B⁻¹ ≺ₐ[peak G] s.share) :
    Solid O P.screen.obj := by
  refine ⟨(h.stack.power _).sector _,?_⟩
  unfold Tray.share at big
  rw [room_mass] at big
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Scale.R.val (Obj.dim (Obj.Sector.obj (Projector.screen P)))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 509000000
   let q7 := Tropic.Step.zero q5
   have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q10 := Scale.v polish
   let q11 := Tropic.Step.one q5
   have q12 := Tropic.Step.cmp_link q5 q10 q6 q11 (@And.right _ _ (@QS_cmp _)) q9
   let q13 := Tropic.Step.two q5
   let q14 := Scale.v ledgerD
   let q15 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q13 q14) (Scale.v G)
   let q16 := Q 509800000
   let q17 := q16 - Scale.R.val (Scale.res G q16)
   let q18 := Tropic.Step.cost q5 q10
   let q19 := Scale.R.val (Scale.res G q10)
   let q20 := |Scale.R.val (Obj.dim (Obj.Sector.obj (Projector.screen P)) - P.codec.n * Lab.mass (Tray.lab s))|
   let q21 := Scale.R.val P.codec.n
   let q22 := Scale.R.val (Lab.mass (Tray.lab s))
   let q23 := q21 * q22
   let q24 := q10 - q19
   let q25 := q2 - Scale.R.val (P.codec.n * Lab.mass (Tray.lab s))
   let q26 := Tropic.Op.sub q5 q20 q25
   let q27 := Scale.R.val (Obj.dim V)
   let q28 := Scale.R.val (Tilt.B (tilt G))
   let q29 := q28⁻¹
   let q30 := q28 * q28
   have q31 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                         (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                         (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 1 q11 29 rfl rfl
   have q32 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q31)
   have q34 := @Nat.le_of_ble_eq_true (Nat.succ 509800000) 510000000 rfl
   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 q16 (Q 510000000) q11) (@Iff.refl _) (Q_gap q34)
   have q36 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_lb q5 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ q35)
   have q40 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                         (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                         (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 0 (Tropic.Step.cost q5 (Q 510000000)) 29 rfl rfl
   have q43 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                         (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                         (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 2 (Q 510000000) 29 rfl rfl
   have q44 := @Iff.mp _ (¬Tropic.Cmp q5 q13 (Q 510000000) q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q45 := Tropic.checked q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                      (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                      (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))))) 29 rfl rfl
   have q47 := fun (q33 : Tropic.Cmp q5 q13 (Tropic.Step.cost q5 (Q 510000000)) q11) => have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 29 rfl rfl) _ _ q31 q33 q36 (Tropic.Mag.rootMark q5 q13) :);
     have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q13 _ q32) _ q37 :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 29 rfl rfl) _ q38 (@Tropic.checked q5 _ _ 29 rfl rfl) :);
     have q41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q40 q39) _ (@Tropic.Mag.weak q5 _ q13 q13 _ _ (@Tropic.spot_intro q5 _ 2 _ 29 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q5 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ q35)
     (Tropic.Mag.rootMark q5 q13)) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q13 _ (Tropic.Mag.ofOne _ _ _ q31)) _ q41 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q43 q44 q12 _ q42 q45 :);
     (Tropic.Mag.finish _ _ q46 :)
   have q48 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q15 _ _ (@Tropic.Mag.rootMark q5 q15))
   have q49 := Tropic.Mag.weak _ _ _ q13 _ _ q40 _ _ q43 (Tropic.Step.cost_ub _ _ q47) q36 q48
   have q50 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q15 _ _ (@Tropic.Mag.rootMark q5 q15))
   have q51 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q31 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q35) q50
   have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q32) _ (Tropic.Mag.plus _ _ _ _ q49 _ q51)
   have q53 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 29 rfl rfl) _ q52 (@Tropic.checked q5 _ _ 29 rfl rfl)
   have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q40 q53) _ (@Tropic.Mag.weak q5 _ q15 q13 _ _ q43 _ _ q40 (Tropic.Step.cost_lb q5 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ q35) q48)
   have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q11 29 rfl rfl))) _ q54
   have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q43 q44 q12 _ q55 q45
   have q62 := @Projector.error _ _ _ _ qi2 qi3 qi4 _ pos (peak G) (tilt G) s P
   have q64 := fun (q61 : Tropic.Cmp q5 q19 q23 q20) => Iff.mp (@Iff.refl _) q62 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q61)
   have q70 := fun (q68 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q68)
   have q75 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                         (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                         (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 10 q6 29 rfl rfl
   have q76 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q77 := Tropic.checked q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                      (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                      (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) 29 rfl rfl
   have q79 := fun (q67 : Tropic.Cmp q5 q13 q18 q11) => have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 q18 29 rfl rfl) _ _ q31 q67 q70 (Tropic.Mag.rootMark q5 q13) :); have q72 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q13 _ q32) _ q71 :); have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 q18 29 rfl rfl) _ q72 (@Tropic.checked q5 _ _ 29 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 10 q6 29 rfl rfl) _ _ q31 (@And.right _ _ (@QS_cmp _)) q9 q73 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q75 q76 q12 _ q74 q77 :); (Tropic.Mag.finish _ _ q78 :)
   have q81 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                         (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                         (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 13 (Tropic.Step.cost q5 q16) 29 rfl rfl
   let q82 := Tropic.Mag.join q5 q6 q16
   have q83 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q82 (Scale.v G))
   have q84 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q83)
   have q85 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 509800000 rfl
   have q86 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q16 q11) (@Iff.refl _) (Q_gap q85)
   have q87 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                         (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                         (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 5 q16 29 rfl rfl
   have q88 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q82 (Scale.v G))
   have q89 := Tropic.Mag.weak _ _ _ q13 _ _ q87 _ _ q81 (Tropic.Step.cost_lb q5 q16) (Tropic.Step.cmp_z _ _ _ _ q86) q88
   have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q81 q84) _ q89
   have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (Tropic.Mag.ofOne _ _ _ q31)) _ q90
   have q92 := Tropic.checked q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                      (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                      (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 5))))))) 29 rfl rfl
   have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q87 q86 q12 _ q91 q92
   have q94 := Tropic.Mag.joinOut _ _ _ _ q93 (@Tropic.Mag.forceOut q5 _ _ q16 q11 _ q31 _ _ q43 q35 q12 _ (@Tropic.Mag.weak q5 _ _ _ _ _ q43 q11 _ q31 (@tall G qi1) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.rightMark q5 _ q82 _ q83))
     (@Tropic.checked q5 _ _ 29 rfl rfl))
   have q98 := fun (q95 : ¬Tropic.Cmp q5 (Scale.v G) q10 q11) => have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q5 _ 9 q10 29 rfl rfl) q95 q12 _ (@Tropic.Mag.weak q5 _ _ q6 q10 _
     (@Tropic.spot_intro q5 _ 9 q10 29 rfl rfl) q11 _ q31 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q13 q18 q10 (Tropic.Step.cost_ub _ _ q79) q70) (@Tropic.Mag.leftMark q5 _ q6 q16 (Tropic.Mag.leftMark _ _ _ _ q83)))
     (@Tropic.checked q5 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q96) :)
   have q99 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q98)
   have q100 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q11 q24) (@Iff.refl _) q99
   have q101 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q79) q70
   have q105 := fun (q80 : Tropic.Cmp q5 q13 q10 q24) => have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ q32) _ (@Tropic.Mag.scaleLB q5 _ _ q10 _ (@Tropic.spot_intro q5 _ 6 q18 29 rfl rfl))) _
     (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q13 q18 _ (@Tropic.spot_intro q5 _ 6 q18 29 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 9 q10 29 rfl rfl) (Tropic.Step.cost_ub _ _ q79) q70 q88) _ (@Tropic.Mag.weak q5 _ _ q13 q10 _
     (@Tropic.spot_intro q5 _ 9 q10 29 rfl rfl) q24 _ (@Tropic.spot_intro q5 _ 14 q24 29 rfl rfl) q80 q101 q88)) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q24 29 rfl rfl) _ _ q31 q100
     (Tropic.Step.cmp_link _ _ _ _ q80 q101) _ q102 (@Tropic.checked q5 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q103) :)
   have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q108 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q106 q107
   have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q10 q19) (Tropic.X.NF.atom q5 q10) (Tropic.X.NF.atom q5 q19) q108
   have q110 := Tropic.X.D.small q5 false q10 false q24 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q109 q105
   have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q112 q107
   have q116 := fun (q66 : ¬Tropic.Cmp q5 q13 q10 q19) => have q111 := (Tropic.X.D.small q5 false q10 false q19 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q19) q66 :); have q114 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q111 q110 q113) (Tropic.X.NF.atom q5 q10) :);
     (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q79) q70 q114 :)
   have q117 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) q101
   have q118 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 8 q19 29 rfl rfl
   have q119 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 7 (Tropic.Step.cost q5 q19) 29 rfl rfl
   have q120 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q13 q19)
   have q121 := Tropic.Mag.weak _ _ _ q13 _ _ q118 _ _ q119 (Tropic.Step.cost_lb q5 q19) q117 (Tropic.Mag.leftMark _ _ _ _ q120)
   have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q19 _ (@Tropic.spot_intro q5 _ 7 _ 29 rfl rfl) (@Tropic.Mag.rightMark q5 _ q13 q19 (@Tropic.Mag.rootMark q5 _))) _ q121
   have q123 := Tropic.Mag.plus _ _ _ _ q122 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q13 q18 _ (@Tropic.spot_intro q5 _ 6 q18 29 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 9 q10 29 rfl rfl) (Tropic.Step.cost_ub _ _ q79) q70
     (Tropic.Mag.leftMark _ _ _ _ q120)) _ (@Tropic.Mag.weak q5 _ _ q13 q10 _ (@Tropic.spot_intro q5 _ 9 q10 29 rfl rfl) q19 _ q118 (Classical.byContradiction q116) q101 (Tropic.Mag.leftMark _ _ _ _ q120)))
   have q124 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 q18 29 rfl rfl) _ q123 (@Tropic.checked q5 _ _ 29 rfl rfl)
   have q125 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q6 29 rfl rfl) _ _ q31 (@And.right _ _ (@QS_cmp _)) q9 q124
   have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q75 q76 q12 _ q125 q77
   have q128 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 11 q20 29 rfl rfl
   have q129 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 12 q23 29 rfl rfl
   have q131 := Tropic.checked q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                       (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h => q19))
                                       (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) 29 rfl rfl
   have q134 := fun (q65 : Tropic.Cmp q5 q13 q23 q20) => have q127 := (Tropic.Step.cmp_link _ _ _ _ q65 (Tropic.Step.cmp_z _ _ _ _ q64) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _ q129 _ _ q128 q65 (Tropic.Step.cmp_z _ _ _ _ q64)
     (Tropic.Mag.leftMark _ _ _ _ q120) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ q128 _ _ q129 q64 q127 _ q130 q131 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q126 q132) :)
   have q135 := Tropic.X.D.small q5 false q23 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q20) q134
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q138 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q139 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q138
   have q140 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q141 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 q140
   have q142 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
   have q143 := Tropic.X.NF.mul q5 q21 q22 q23 q137 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q139 (@Eq.refl
     (Hy ℝ) q23) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q22) q142
   let q144 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q146 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q144
   have q147 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q145 q146
   have q148 := Tropic.X.NF.sub q5 q2 q23 q25 q144 q139 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q144 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q138)) (Tropic.Op.subRow q5 q2 q23) (Tropic.X.NF.atom q5 q2) q143 q147
   have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q151 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q152 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q150 q151
   have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q149 q152 q153
   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q25) (Tropic.X.NF.atom q5 q20) q148 q154
   have q158 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q149 q150 q158
   have q160 := Tropic.X.NF.sub _ q7 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q25) (@Eq.refl (Hy ℝ) q7) q148 q159
   have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q145 q151
   have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q161 q162 q153
   have q164 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 (Tropic.Op.neg q5 q25)) (Tropic.X.NF.atom q5 q20) q160 q163
   have q165 := Tropic.X.D.good _ true q26 false _ _ q164 (@Tropic.Op.maxY q5 q25 _)
   have q167 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q168 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q167 (@Eq.refl Bool true)
   have q169 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q170 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q138)
   have q171 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q169 q170
   have q172 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q144 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q138))
   have q173 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q171 q172
   have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q175 q145 q158
   have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q161 q176 q158
   have q185 := fun (q156 : Tropic.Cmp q5 q13 q23 q26) => have q180 := (fun (q157 : ¬Tropic.Promo q5 true q26 q20) => have q166 := (Tropic.X.D.lack q5 q26 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q20) q157 :); have q174 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q166 q168) q165 q173 :);
     have q178 := (Tropic.Step.sign_zero _ q26 (@Tropic.Op.maxX q5 q25 _) (Tropic.X.D.doneNeg _ _ _ _ _ q174 q155 q177) :); (Tropic.Step.cmp_link _ _ _ _ q156 (Tropic.Step.cmp_z _ _ _ _ q64) q178 :) :);
     have q181 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180) :); have q182 := (Tropic.Step.cmp_link _ _ _ _ q156 (Tropic.Step.cmp_z _ _ _ _ q64) :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ q128 _ _ q129 q64
     (Tropic.Step.cmp_link _ q13 _ _ q181 q182) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q13 q23 _ q129 q26 _ (@Tropic.spot_intro q5 _ 15 q26 29 rfl rfl) q156 (Tropic.Step.cmp_z _ _ _ _ q64)
     (Tropic.Mag.leftMark _ _ _ _ q120)) _ (@Tropic.Mag.weak q5 _ _ q13 q26 _ (@Tropic.spot_intro q5 _ 15 q26 29 rfl rfl) q20 _ q128 q181 q182 (Tropic.Mag.leftMark _ _ _ _ q120))) (@Tropic.checked q5 _ _ 29 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q126 q183) :)
   have q186 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q139
   have q187 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q175 q186
   have q188 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q139
   have q189 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q187 q188
   have q190 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q135 q136) (Tropic.X.D.small _ false _ false _ _ q155 q185) q189
   have q192 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q161 q186
   have q194 := fun (q60 : ¬Tropic.Cmp q5 q13 q23 q2) => have q191 := (Tropic.X.D.small q5 false q23 false q2 q144 (Tropic.X.NF.atom q5 q2) q60 :); have q193 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q191 q190 q192) q143 :); (Tropic.Step.cmp_z _ _ _ _ q64 q193 :)
   have q195 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q64)
   have q199 := fun (q197 : ¬Tropic.Cmp q5 (Scale.v G) q16 q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 _ q82 _ q94 (@Tropic.Mag.forceOut q5 _ _ _ q11 _ q31 q16 _ q87 q197 q12 _ q91 q92))
   have q200 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q199)
   have q201 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q11 q17) (@Iff.refl _) q200
   have q207 := Tropic.Mag.marked _ _ _ _ _ q81 (@Tropic.Mag.rightMark q5 _ q6 q16 (@Tropic.Mag.leftMark q5 _ q82 q14 (@Tropic.Mag.rootMark q5 _)))
   have q208 := Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.weak q5 _ _ q13 q16 _ q87 _ _ q81 (Tropic.Step.cost_lb q5 q16) (Tropic.Step.cmp_z _ _ _ _ q86) (@Tropic.Mag.twoMark q5 _))
   have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (Tropic.Mag.ofOne _ _ _ q31)) _ q208
   have q210 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q87 q86 q12 _ q209 q92
   have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q43 q35 q12 _ (@Tropic.Mag.weak q5 _ _ q14 _ _ q43 q11 _ q31 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.rightMark q5 _ q82 q14
     (@Tropic.Mag.rootMark q5 _))) (@Tropic.checked q5 _ _ 29 rfl (@Eq.refl Bool true))
   have q214 := fun (q212 : ¬Tropic.Cmp q5 q14 q11 q27) => @Iff.mp _ (¬¬Grow q14 1 q27) (Iff.refl (¬Scale.Tiny ledgerD q27)) (mass h) (@Iff.mpr _ _ (@Iff.refl _) q212)
   have q215 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q5 _ 16 q27 29 rfl rfl) (Classical.byContradiction q214) q12 (@Tropic.Mag.rightMark q5 _ q82 q14 (@Tropic.Mag.rootMark q5 _))
   let q216 := Tropic.Mag.join q5 q82 q14
   have q217 := Tropic.Mag.ofUnit _ _ q216 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q21 _ (@Tropic.spot_intro q5 _ 17 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q5 _ 18 q22 29 rfl rfl) q23 _ q129 (@Eq.refl (Hy ℝ) q23)
     (Tropic.Step.cmp_z _ _ _ _ q64)))
   have q218 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (Tropic.Mag.ofOne _ _ _ q31)) _ (Tropic.Mag.plus _ _ _ _ q215 _ q217)
   have q220 := Tropic.Step.inv_good q5 q27 (Tropic.Op.inv q5 q27) rfl true true
   have q221 := Tropic.Step.inv_good q5 q27 (Tropic.Op.inv q5 q27) rfl false false
   have q224 := fun (q219 : Tropic.Good q5 false false q27) => have q222 := (Iff.mp q220 (Tropic.Step.of_zero _ _ true (Iff.mpr q221 q219)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q27) (¬Tropic.Good q5 true true q27) (Tropic.Op.ltNot q5 q7 q27) (Iff.mp (@RTrop.lt G 0 (Obj.dim V)) pos) q222 :)
   have q225 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 16 q27 29 rfl rfl
   have q226 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 19 (Tropic.Op.inv q5 q27) 29 rfl rfl
   have q227 := Tropic.Mag.ofInv _ _ _ _ q225 _ _ q226 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q5 q27)) q224
   have q228 := Tropic.Mag.ofUnit _ _ q216 _ (Tropic.Mag.negUnit _ _ _ q227)
   have q231 := fun (q229 : Tropic.Cmp q5 q19 (q22 / q27) q29) => Iff.mp (@Iff.refl _) big (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q229)
   have q232 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q5 _ 18 q22 29 rfl rfl) _ _ q226 _ _ (@Tropic.spot_intro q5 _ 20 _ 29 rfl rfl) (Tropic.Op.divRow q5 q22 q27) (Tropic.Step.cmp_z _ _ _ _ q231)
   have q238 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 22 q29 29 rfl rfl
   have q239 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 20 (q22 / q27) 29 rfl rfl
   have q241 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 21 q28 29 rfl rfl
   have q242 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 (Q 510000000)) (Tropic.fork q5 1 (fun h => q11) fun h => Q 510000000))
                                          (Tropic.fork q5 3 (fun h => q2) (Tropic.fork q5 4 (fun h => q17) fun h => q16))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) fun h =>
                                          q19)) (Tropic.fork q5 9 (fun h => q10) (Tropic.fork q5 10 (fun h => q6) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q23) (Tropic.fork q5 13 (fun h =>
     Tropic.Step.cost q5 q16) fun h => q24)) (Tropic.fork q5 15 (fun h => q26) (Tropic.fork q5 16 (fun h => q27) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q22) (Tropic.fork q5 19 (fun h => Tropic.Op.inv q5 q27)
     fun h => q22 / q27)) (Tropic.fork q5 21 (fun h => q28) (Tropic.fork q5 22 (fun h => q29) fun h => q30)))) }) 23 q30 29 rfl rfl
   have q252 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q253 := Tropic.Op.subRow q5 (Scale.R.val (Tilt.M (tilt G))) q21
   have q254 := Tropic.X.NF.atom q5 (Scale.R.val (Tilt.M (tilt G)))
   have q255 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q256 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Tilt.M (tilt G))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))
   have q257 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q255 q256
   have q258 := Tropic.X.NF.sub _ _ _ _ _ _ _ q253 q254 (Tropic.X.NF.atom q5 q21) q257
   have q259 := Tropic.Op.leSub q5 (Scale.R.val (Tilt.M (tilt G))) q21
   have q260 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val (Tilt.M (tilt G))) q21)) q259 (@Iff.mp _ _ (@RTrop.le G _ _) (@Codec.many G κ C V _ _ qi2 qi4 _ _ _))
   have q261 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Tilt.M (tilt G))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q262 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q261 q255 q158
   have q263 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q30 _ _ _ q258 q260) q262
   have q264 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Tilt.M (tilt G))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))
   have q265 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q255 q264
   have q267 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q268 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q28 _ _ _ 1 1 q267
   have q269 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q268 rfl
   let q270 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q271 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q28 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q272 := Tropic.X.NF.mul q5 q28 q28 q30 q270 q270 q271 rfl (Tropic.X.NF.atom q5 q28) (Tropic.X.NF.atom q5 q28) q269
   have q273 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q270 q271
   have q274 := Tropic.X.NF.add q5 q28 q30 (q28 + Scale.R.val (Tilt.B (tilt G) * Tilt.B (tilt G))) q270 q271 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q271 q270) rfl (Tropic.X.NF.atom q5 q28) q272 q273
   have q275 := Tropic.Op.subRow q5 (Scale.R.val (Tilt.M (tilt G))) (q28 + Scale.R.val (Tilt.B (tilt G) * Tilt.B (tilt G)))
   have q276 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q28 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q277 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q278 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q276 q277 q158
   have q279 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Tilt.M (tilt G))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))
   have q280 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q278 q279
   have q281 := Tropic.X.NF.sub _ _ _ _ _ _ _ q275 q254 q274 q280
   have q282 := @Iff.mp (Scale.R.val (Tilt.M (tilt G)) = Scale.R.val (Tilt.B (tilt G) + Tilt.B (tilt G) * Tilt.B (tilt G))) (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.R.val (Tilt.M (tilt G))) (q28 + Scale.R.val (Tilt.B
     (tilt G) * Tilt.B (tilt G))))) (@Tropic.Op.eqSub q5 _ _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@Tilt.MB G _))
   have q283 := Tropic.X.D.good _ _ q30 _ _ _ q281 (Tropic.Step.of_zero _ _ false q282)
   have q285 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q286 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q28 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q287 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q285 q286
   have q288 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q28 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Tilt.M (tilt G))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q289 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q287 q288
   have q290 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Tilt.M (tilt G))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q291 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q290 q286
   have q299 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q28 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@tilt_B G qi1)))
   have q300 := Tropic.Op.subRow q5 q28 (Scale.R.val (Scale.res G q16))
   have q301 := Tropic.X.NF.atom q5 (Scale.R.val (Scale.res G q16))
   have q302 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q270
   have q303 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Scale.res G q16)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q304 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q303 q302
   have q305 := Tropic.X.NF.sub _ _ _ _ _ _ _ q300 (Tropic.X.NF.atom q5 q28) q301 q304
   have q306 := Tropic.Op.subRow q5 q16 (Scale.R.val (Scale.res G q16))
   have q307 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q308 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q303 q307
   have q309 := Tropic.X.NF.sub _ _ _ _ _ _ _ q306 (Tropic.X.NF.atom q5 q16) q301 q308
   have q311 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q312 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q303 q311 q158
   have q313 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q270 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q314 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q304 q313
   have q316 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q317 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q277 q316
   have q319 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q327 := fun (q1 : ¬¬Scale.Tiny ledgerD q2) => have q58 := (fun (q57 : ¬¬Grow q14 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q57) :); have q59 := (@Iff.mp _ (¬Tropic.Cmp q5 q14 q11 q2) (@Iff.refl _) (Classical.byContradiction q58) :);
     have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q2 29 rfl rfl) _ _ q31 q59 q195 _ (@Tropic.Mag.weak q5 _ q15 _ q11 _ q31 q2 _ (@Tropic.spot_intro q5 _ 3 q2 29 rfl rfl) (@Tropic.X.G.lower q5 _ q2
     (@XRTrop.val G _) (@Eq.refl Bool true) q195) q12 (@Tropic.Mag.rightMark q5 q15 _ _ (@Tropic.Mag.rootMark q5 q15))) (@Tropic.checked q5 _ _ 29 rfl (@Eq.refl Bool true)) :); have q297 := (fun (q203 : Tropic.Promo q5 true q16 q28) =>
     have q205 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q203) (Tropic.Step.cmp_z _ _ _ _ q86) :); have q233 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q216 _ q232) _ (@Tropic.Mag.ofUnit q5 _ q216 _
     (@Tropic.Mag.ofInv q5 _ q28 _ (@Tropic.spot_intro q5 _ 21 q28 29 rfl rfl) q29 _ (@Tropic.spot_intro q5 _ 22 q29 29 rfl rfl) rfl q205)) :); have q234 := (Tropic.Mag.plus _ _ _ _ q218 _ (Tropic.Mag.plus _ _ _ _ q228 _ q233) :);
     have q237 := (fun (q235 : Tropic.Good q5 false false q29) => Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q203) (Tropic.Step.cmp_z _ _ _ _ q86) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q28 q29 rfl _ _) q235) :);
     have q240 := (Tropic.Mag.strong _ _ q216 _ _ _ q238 _ _ q239 q231 q237 :); have q243 := (Tropic.Mag.ofMul _ _ _ _ q241 _ _ q241 _ _ q242 (@Eq.refl (Hy ℝ) q30) (Tropic.Step.prod_nz q5 q28 q28 q30 rfl q205 q205) :);
     have q244 := (Tropic.Mag.ofUnit _ _ q216 _ (Tropic.Mag.negUnit _ _ _ q243) :); have q245 := (Tropic.Mag.plus _ _ _ _ q244 _ (@Tropic.Mag.strong q5 _ q216 q6 q11 _ q31 q16 _ q87 q86 q12) :); have q250 := (fun
     (q206 : Tropic.Promo q5 true q30 q21) => have q246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q216 q13 q16 _ q87 q28 _ q241 (Tropic.Step.promo_cmp _ _ _ _ q203) (Tropic.Step.cmp_z _ _ _ _ q86) (@Tropic.Mag.twoMark q5 q216)) _
     (@Tropic.Mag.plus q5 _ q216 _ (@Tropic.Mag.weak q5 _ q216 q13 q30 _ q242 q21 _ (@Tropic.spot_intro q5 _ 17 q21 29 rfl rfl) (@Tropic.Step.promo_cmp q5 q30 q21 _ q206) (Tropic.Step.prod_nz q5 q28 q28 q30 rfl q205 q205)
     (@Tropic.Mag.twoMark q5 q216)) _ (@Tropic.Mag.weak q5 _ q216 q13 q23 _ q129 q2 _ (@Tropic.spot_intro q5 _ 3 q2 29 rfl rfl) (Classical.byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q64) (@Tropic.Mag.twoMark q5 q216))) :);
     have q247 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q240 _ q245) _ q246 :); have q248 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q2 29 rfl rfl) _ _ q31 q59 q195 _ (Tropic.Mag.plus _ _ _ _ q234 _ q247)
     (@Tropic.checked q5 _ _ 29 rfl (@Eq.refl Bool true)) :); have q249 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q210 q211) q248 :); (Tropic.Mag.finish _ _ q249 :) :); have q251 := (Tropic.X.D.lack q5 q30 true q21 q137
     (Tropic.X.NF.atom q5 q21) q250 :); have q266 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q251 q252) q263 q265 :); have q295 := (fun (q204 : Tropic.Good q5 true false q29) =>
     have q284 := (Tropic.X.D.good q5 true q30 false q28 q270 (Tropic.X.NF.atom q5 q28) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q28 q29 rfl _ _) q204) :); have q292 := (Tropic.X.D.plus _ _ _ _ _ _ q266
     (Tropic.X.D.plus _ _ _ _ _ _ q284 q283 q289) q291 :); have q293 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q5 q28 q30 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q292 q272 q276) :);
     (Tropic.Step.prod_nz q5 q28 q28 q30 rfl q205 q205 q293 :) :); have q296 := (Iff.mp (Tropic.Step.inv_good q5 q28 q29 rfl true true) (Tropic.Step.sign_cover _ _ q295) :); (Tropic.Step.promo_sign _ _ _ _ q203 q296 :) :);
     have q298 := (Tropic.X.D.lack q5 q16 true q28 q270 (Tropic.X.NF.atom q5 q28) q297 :); have q322 := (fun (q202 : ¬Tropic.Promo q5 true q16 q17) => have q310 := (Tropic.X.D.lack q5 q16 true q17 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Scale.res G q16)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q309 q202 :); have q315 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.good _ _ q16 _ _ _ q305 q299) (Tropic.X.D.negate _ _ _ _ _ q310 q312) q314 :); have q318 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q298 q285) q315 q317 :); have q320 := (Tropic.X.D.doneNeg _ _ _ _ _ q318
     (Tropic.X.NF.atom q5 q16) q319 :); (@Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q7 q16) (@And.left _ _ (@Q_large _)) q320 :) :); have q323 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q322) :);
     have q324 := (Tropic.Step.cmp_link _ q13 _ _ q323 (Tropic.Step.cmp_z _ _ _ _ q86) :); have q325 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 q17 29 rfl rfl) _ _ q31 q201 q324 _ (@Tropic.Mag.plus q5 _ q15 _
     (@Tropic.Mag.strong q5 _ q15 q6 q11 _ q31 q16 _ q87 q86 q12) _ (@Tropic.Mag.weak q5 _ q15 q13 q16 _ q87 q17 _ (@Tropic.spot_intro q5 _ 4 q17 29 rfl rfl) q323 (Tropic.Step.cmp_z _ _ _ _ q86) q48)) (@Tropic.checked q5 _ _ 29 rfl
     (@Eq.refl Bool true)) :); have q326 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q196) q325 :); (Tropic.Mag.finish _ _ q326 :)
   exact Classical.byContradiction q327)

end OAI.NumberTheory.RankCircuits.XTR.Player
