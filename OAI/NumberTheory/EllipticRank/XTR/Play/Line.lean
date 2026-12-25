-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

def stepGain (g : Gain) (x : ℤˢ) : Gain where
  val := g.val * |(val (entr x) : ℝˢ)|
  nn := by (set_option backward.isDefEq.respectTransparency false in
            let q2 : (Hy ℝ) := |hintCast (val (entr x))|
            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
            have q5 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (hintCast (val (entr x)))) (Tropic.fork q4 1 (fun h => hintCast (val (entr x))) fun h => Tropic.Step.zero q4))
                                                 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val (entr x)))))) }) 3
              (Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) 15 rfl rfl
            have q6 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (hintCast (val (entr x)))) (Tropic.fork q4 1 (fun h => hintCast (val (entr x))) fun h => Tropic.Step.zero q4))
                                                 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val (entr x)))))) }) 1
              (hintCast (val (entr x))) 15 rfl rfl
            have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (hintCast (val (entr x)))) (Tropic.fork q4 1 (fun h => hintCast (val (entr x))) fun h => Tropic.Step.zero q4))
                                                 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val
              (entr x)))))) }) 4 q2 15 rfl rfl
            have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 q2 (hintCast (val (entr x))))
            have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) q2 _ q7 (@Tropic.Op.subRow q4 q2 _))
            have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
            have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) (Tropic.Op.negRow q4 (hintCast (val (entr x))))
            have q12 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q10)
            have q13 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
            have q14 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (hintCast (val (entr x)))) (Tropic.fork q4 1 (fun h => hintCast (val (entr x))) fun h => Tropic.Step.zero q4))
                                                  (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val (entr x)))))) }) 2
              (Tropic.Step.zero q4) 15 rfl rfl
            have q15 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q14 (Tropic.Step.of_zero _ _ false q13)
            have q16 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 15 2)) q15
            have q17 := Tropic.Lin.ofGood _ _ true q2 false _ _ q5 (@Tropic.Op.maxX q4 _ _)
            have q18 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (hintCast (val (entr x)))) (Tropic.fork q4 1 (fun h => hintCast (val (entr x))) fun h => Tropic.Step.zero q4))
                                                  (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val (entr x)))))) }) 5
              (Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val (entr x))))) 15 rfl rfl
            have q19 := Tropic.Op.maxY q4 (hintCast (val (entr x))) (Tropic.Op.neg q4 (hintCast (val (entr x))))
            have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q17 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Lin.ofGood _ _ true q2 false _ _ q18 q19)
            have q24 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (hintCast (val (entr x)))) (Tropic.fork q4 1 (fun h => hintCast (val (entr x))) fun h => Tropic.Step.zero q4))
                                               (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val (entr x)))))) })
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 2)))
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2))) 15 rfl rfl
            have q26 := fun (q1 : ¬0 ≤ g.val * q2) => have q23 := (fun (q21 : Tropic.Good q4 true false q2) => have q22 := (Tropic.Step.prod_sign q4 g.val q2 (g.val * q2) rfl false false (And.left (cost g)) q21 :); (q1 q22 :) :);
              (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (hintCast (val (entr x)))) (Tropic.fork q4 1 (fun h => hintCast (val (entr x))) fun h => Tropic.Step.zero q4))
                                         (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q2 (hintCast (val (entr x)))) (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Tropic.Op.neg q4 (hintCast (val (entr x)))))) }) true q2 false
                 (Tropic.Pack.spot (Nat.pow 15 4)) q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot
                 (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 1 q24 q23 :)
            exact Classical.byContradiction q26)
  small := by (set_option backward.isDefEq.respectTransparency false in
               let q2 : (Hy ℝ) := hintCast (val (entr x))
               let q3 := |q2|
               let q4 := g.val * q3
               have q5 := @Nat.le_of_ble_eq_true (Nat.succ 503600000) 509000000 rfl
               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
               let q8 := Q 503600000
               let q9 := Tropic.Step.one q7
               have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q 509000000) q9) (@Iff.refl _) (Q_gap q5)
               let q11 := Scale.v (QS 509000000)
               have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
               let q13 : (Hy ℝ) := hintCast |val (entr x)|
               let q14 : (Hy ℝ) := hintCast (hnatCast cap + 1)
               let q15 := Tropic.Op.sub q7 q13 q14
               let q16 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q8) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q8) fun h => Q 509000000)) (Tropic.fork q7 5
                 (Tropic.fork q7 4 (fun h => q4) fun h => g.val) (Tropic.fork q7 6 (fun h => q3) fun h => q15)) }
               have q17 := Tropic.spot_intro q7 q16 2 (Tropic.Step.cost q7 q8) 15 rfl rfl
               let q18 := Tropic.Step.two q7
               let q19 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q18 q8) q11
               have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q19)
               have q21 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q20)
               let q23 := Tropic.Step.zero q7
               have q25 := fun (q22 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q23 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q22)
               have q26 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q7 q16 1 q8 15 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q7 q8) q25 (Tropic.Mag.leftMark _ _ _ _ q20)
               have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q26)
               have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q8 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
               have q29 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
               have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q8 15 rfl rfl) q28 q12 _ q27 q29
               have q31 := Tropic.spot_intro q7 q16 3 (Q 509000000) 15 rfl rfl
               have q32 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q7 q19 _ q11 (Tropic.Mag.rootMark q7 q19))
               have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) _ _ q31 q10 q12 _ q32 (@Tropic.checked q7 q16 _ 15 rfl rfl)
               have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl)
               have q42 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q41)
               have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q55 := Tropic.Op.aliasEq q7 (hintCast 1) q9 Cash.NSARules.int_one
               have q56 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
               let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q59 := Tropic.X.NF.scale q7 q9 (hintCast 1) q58 q58 0 1 0 0 rfl q55 (Tropic.X.NF.one q7) q57
               let q60 : (Hy ℝ) := hintCast (hnatCast cap)
               let q61 := q60 + hintCast 1
               let q62 : (Hy ℝ) := hnatCast (QN 503600000)
               have q63 := Tropic.Op.aliasEq q7 q60 q62 (Cash.NSARules.int_nat cap)
               let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q62 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q65 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q64
               have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
               let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q64
               have q68 := Tropic.X.NF.scale q7 q62 q60 q67 q67 0 1 0 0 (@Eq.refl Bool true) q63 (Tropic.X.NF.atom q7 q62) q66
               have q69 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q67 q58
               let q70 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q58 q67
               have q71 := Tropic.X.NF.add q7 q60 (hintCast 1) q61 q67 q58 q70 (@Eq.refl (Hy ℝ) q61) q68 q59 q69
               have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q58 q67
               have q73 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q57 q66 q72
               have q74 := Tropic.X.NF.scale q7 q61 q14 q70 q70 0 1 0 0 rfl (@Tropic.Op.aliasEq q7 q14 _ (@Cash.NSARules.int_add _ _)) q71 q73
               have q75 := Tropic.Op.aliasEq q7 q13 q3 (Cash.NSARules.int_abs (val (entr x)))
               let q76 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q77 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q76
               have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
               let q79 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q76
               have q80 := Tropic.X.NF.scale q7 q3 q13 q79 q79 0 1 0 0 (@Eq.refl Bool true) q75 (Tropic.X.NF.atom q7 q3) q78
               have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q79
               have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q84 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
               let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q64
               have q86 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q85 q58 q67 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q82 q83 q84
               have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q86 q81
               have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q14) q80 q74 q87
               let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q100 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q99 q81
               have q101 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q2) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q2) q100
               let q102 := Tropic.Op.neg q7 q2
               have q103 := Tropic.X.D.good _ true q15 false _ _ q101 (Tropic.Op.maxX q7 q2 q102)
               have q104 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q98
               have q105 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q104 (@Eq.refl Bool true)
               have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q77 rfl
               let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 1⟩) q98
               let q108 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) q76
               have q109 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q107 q108
               have q110 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q105 q106 q109
               have q111 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q107 q108)
               have q113 := Tropic.X.NF.sub _ q23 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q2) rfl (Tropic.X.NF.atom q7 q2) q99
               have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q115 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q98) q79 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q98) (@Cash.Proof.z (Hy ℝ)
                 (Tropic.X.NF.setup q7)) q79 q114 q81
               have q116 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q102) (Tropic.X.NF.atom q7 q3) q113 q115
               have q117 := Tropic.X.D.good _ true q15 false _ _ q116 (Tropic.Op.maxY q7 q2 q102)
               have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q104 rfl
               let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 1⟩) q98
               have q120 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q119 q108
               have q121 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q118 q106 q120
               let q122 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
               have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q124 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q67
               have q125 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q123 q124
               have q126 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q62 q8) (Tropic.X.NF.atom q7 q62) (Tropic.X.NF.atom q7 q8) q125
               have q127 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q62 q8) (@QN_cast _))
               have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q129 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q122) q67 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q122) q85 (@Cash.Proof.z (Hy ℝ)
                 (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q123 q128 q84
               have q130 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q126 q127) q129
               have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q133 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q85
               have q134 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q122) q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q122) (@Cash.Proof.z (Hy ℝ)
                 (Tropic.X.NF.setup q7)) q85 q123 q133
               have q136 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q119 q108) q85
               have q138 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q85
               have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q98 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
               have q140 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q76 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
               have q141 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q107 q108 q119 q108 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q79 q79 q139 q140 q81
               have q142 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q85) q79
               have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q138 q141 q142
               let q145 := Tropic.Op.mul q7 g.val q15
               have q147 := Tropic.X.Map.weak q7 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|val (entr x)|) (hnatCast cap + 1)
               have q148 := @Iff.mp _ (Tropic.Good q7 true true q15) q147 (val_le (entr x))
               have q149 := Tropic.Step.prod_sign q7 g.val q15 q145 (@Eq.refl (Hy ℝ) q145) false true (And.left (cost g)) q148
               have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               let q159 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q76
               have q160 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                 (Tropic.X.NF.setup q7))) q85) q79 q70 q159 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q86 q158 q84
               have q162 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q82 q124
               have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q67 q159
               have q164 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) q70 q159 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q67 (@Cash.Proof.node (Hy ℝ)
                 (Tropic.X.NF.setup q7) q67 q159) q162 q163
               have q166 := Tropic.X.D.good _ false q3 true _ _ q126 (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q62 q8) (@QN_cast _))
               have q168 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q159
               have q169 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q67 q159 q85 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q159 q128 q168
               have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q179 := fun (q1 : ¬Scale.Mod polish q4) => have q36 := (fun (q34 : Tropic.Good q7 false false g.val) => Tropic.Step.cmp_z q7 q11 q4 q9 q1 (Tropic.Step.prod_left q7 g.val q3 q4 rfl q34) :);
                 have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 5 g.val 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) (And.right (cost g)) q36 (@Tropic.Mag.rightMark q7 q19 _ q11
                 (Tropic.Mag.rootMark q7 q19)) :); have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q16 q19 _ (@Tropic.Mag.ofMul q7 q16 _ _ (@Tropic.spot_intro q7 q16 5 _ 15 rfl rfl) q3 _
                 (@Tropic.spot_intro q7 q16 6 q3 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q16 4 q4 15 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q11 q4 q9 q1))) _ q37 :); have q43 := (Tropic.Mag.ofMul _ _ _ _
                 (Tropic.spot_intro q7 q16 5 g.val 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q4 15 rfl rfl) (@Eq.refl (Hy ℝ) q4) (Tropic.Step.cmp_z q7 q11 q4 q9 q1) :);
                 have q44 := (Tropic.Mag.ofUnit q7 q16 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) q43 :);
                 have q47 := (fun (q45 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_z q7 q11 q4 q9 q1 (Tropic.Step.prod_right q7 g.val q3 q4 rfl q45) :); have q52 := (fun (q40 : Tropic.Cmp q7 q18 q3 q9) =>
                 have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) q40 q47 (Tropic.Mag.leftMark _ _ _ _ q20) :); have q49 := (Tropic.Mag.plus _ _ _ _
                 (Tropic.Mag.plus _ _ _ _ q42 _ q44) _ (Tropic.Mag.plus _ _ _ _ q37 _ q48) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) _ _
                 (Tropic.spot_intro q7 q16 4 q4 15 rfl rfl) q1 q12 _ q49 (@Tropic.checked q7 q16 _ 15 rfl rfl) :); have q51 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q33) q50 :); (Tropic.Mag.finish _ _ q51 :) :);
                 have q53 := (Tropic.X.D.small _ false _ true q9 _ (Tropic.X.NF.one q7) q52 :); have q157 := (fun (q89 : Tropic.Cmp q7 q18 q3 q15) => have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q3 15 rfl rfl) _ _
                 (Tropic.spot_intro q7 q16 7 q15 15 rfl rfl) q89 q47 (Tropic.Mag.leftMark _ _ _ _ q20) :); have q96 := (fun (q92 : Tropic.Cmp q7 q18 q15 q9) => have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q44) _
                 (@Tropic.Mag.plus q7 q16 q19 _ q37 _ (@Tropic.Mag.plus q7 q16 q19 _ q90 _ (@Tropic.Mag.weak q7 q16 q19 q18 q15 _ (Tropic.spot_intro q7 q16 7 q15 15 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) q92
                 (Tropic.Step.cmp_link _ _ _ _ q89 q47) (Tropic.Mag.leftMark _ _ _ _ q20)))) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) _ _
                 (Tropic.spot_intro q7 q16 4 q4 15 rfl rfl) q1 q12 _ q93 (@Tropic.checked q7 q16 _ 15 rfl (@Eq.refl Bool true)) :); have q95 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q33) q94 :);
                 (Tropic.Mag.finish _ _ q95 :) :); have q97 := (Tropic.X.D.small _ true _ true q9 _ (Tropic.X.NF.one q7) q96 :); have q112 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q97 q54)
                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q103 q110) q111 :); have q151 := (fun (q91 : ¬Tropic.Cmp q7 q18 q15 q8) => have q132 := (Tropic.X.D.small q7 true q15 true q8 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
                 (⟨1, 0, 0⟩) q122) (Tropic.X.NF.atom q7 q8) q91 :); have q135 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q132 q131) q130 q134 :); have q137 := (Tropic.X.D.plus _ _ _ _ _ _
                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q117 q121) q135 q136 :); have q144 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q112 q137 q143) q88 :); have q146 := (Tropic.Step.prod_sign q7 g.val q15 q145 (@Eq.refl
                 (Hy ℝ) q145) false false (And.left (cost g)) q144 :); (Tropic.Step.prod_nz q7 g.val q15 q145 (@Eq.refl (Hy ℝ) q145) q36 (Tropic.Step.cmp_link _ _ _ _ q89 q47) (Tropic.Step.sign_zero q7 q145 q146 q149) :) :);
                 have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 7 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q8 15 rfl rfl) (Classical.byContradiction q151) (Tropic.Step.cmp_link _ _ _ _ q89 q47)
                 (Tropic.Mag.leftMark _ _ _ _ q20) :); have q153 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q90 _ q152) :); have q154 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q16 q19 _ q44 _
                 (@Tropic.Mag.plus q7 q16 q19 _ q37 _ q21)) _ q153 :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q4 15 rfl rfl) q1 q12 _ q154
                 (@Tropic.checked q7 q16 _ 15 rfl (@Eq.refl Bool true)) :); have q156 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q33) q155 :); (Tropic.Mag.finish _ _ q156 :) :); have q161 := (Tropic.X.D.negate _ _ _ _ _
                 (Tropic.X.D.small _ false _ true _ _ q88 q157) q160 :); have q165 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q53 q54) q161 q164 :); have q174 := (fun (q39 : ¬Tropic.Cmp q7 q18 q3 q8) =>
                 have q167 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q7 _ q3 _ _ (@Tropic.X.D.small q7 _ q3 _ q8 _ (Tropic.X.NF.atom q7 q8) q39) q131) (Tropic.X.D.negate _ _ _ _ _ q166 q129) q134 :);
                 have q170 := (Tropic.X.D.plus q7 false q3 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q67 q159) q85 q159 q165 q167 q169 :); have q172 := (Tropic.X.D.doneNeg q7 false q3 q159 q79 q170 (Tropic.X.NF.atom q7 q3) q171 :);
                 (Tropic.Step.cmp_z q7 q11 q4 q9 q1 (Tropic.Step.prod_right q7 g.val q3 q4 rfl q172) :) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q8 15 rfl rfl)
                 (Classical.byContradiction q174) q47 (Tropic.Mag.leftMark _ _ _ _ q20) :); have q176 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q26 _ q175) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro q7 q16 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q4 15 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q38 _ q176) (@Tropic.checked q7 q16 _ 15 rfl (@Eq.refl Bool true)) :);
                 have q178 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q33) q177 :); (Tropic.Mag.finish _ _ q178 :)
               exact Classical.byContradiction q179)

theorem legal_stepGain : Legal stepGain := by unfold stepGain; (set_option backward.isDefEq.respectTransparency false in
                                                                let q6 := internalSpace Dyn
                                                                have q23 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                have q38 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q39 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q38 }
                                                                let q41 := Tropic.Step.zero q39
                                                                have q50 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q41)
                                                                have q72 := @Nat.le_of_ble_eq_true (Nat.succ 503600000) 509000000 rfl
                                                                let q73 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q38 }
                                                                let q74 := Q 503600000
                                                                let q75 := Tropic.Step.one q73
                                                                have q76 := @Iff.mp _ (¬Tropic.Cmp q73 q74 (Q 509000000) q75) (@Iff.refl _) (Q_gap q72)
                                                                let q77 := Scale.v (QS 509000000)
                                                                have q78 := Tropic.Step.cmp_link q73 q77 (Q 509000000) q75 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q76)
                                                                let q79 := Tropic.Step.cost q73 q74
                                                                let q81 : (Hy ℝ) := hintCast (hnatCast cap + 1)
                                                                let q84 := Tropic.Step.two q73
                                                                let q85 := Tropic.Mag.join q73 (Tropic.Mag.join q73 q84 q74) q77
                                                                have q86 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q73 q85)
                                                                let q89 := Tropic.Step.zero q73
                                                                have q91 := fun (q88 : Tropic.Good q73 false false q74) => @Iff.mp (0 < q74) (¬Tropic.Good q73 true true q74) (Tropic.Op.ltNot q73 q89 q74) (@And.left _ _ (@Q_large _))
                                                                  (Tropic.Step.of_zero q73 q74 true q88)
                                                                have q94 := @Iff.mp _ (¬Tropic.Cmp q73 q84 q74 q75) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q121 := Tropic.Op.aliasEq q73 (hintCast 1) q75 Cash.NSARules.int_one
                                                                have q122 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))
                                                                have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q73) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                                                let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))
                                                                have q125 := Tropic.X.NF.scale q73 q75 (hintCast 1) q124 q124 0 1 0 0 rfl q121 (Tropic.X.NF.one q73) q123
                                                                let q126 : (Hy ℝ) := hintCast (hnatCast cap)
                                                                let q127 := q126 + hintCast 1
                                                                let q128 : (Hy ℝ) := hnatCast (QN 503600000)
                                                                have q129 := Tropic.Op.aliasEq q73 q126 q128 (Cash.NSARules.int_nat cap)
                                                                let q130 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q73) q128 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))
                                                                have q131 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q73) q130
                                                                have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q73) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 (@Eq.refl Bool true)
                                                                let q133 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨1, 0, 0⟩) q130
                                                                have q134 := Tropic.X.NF.scale q73 q128 q126 q133 q133 0 1 0 0 (@Eq.refl Bool true) q129 (Tropic.X.NF.atom q73 q128) q132
                                                                have q135 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q73) q133 q124
                                                                let q136 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q73) q124 q133
                                                                have q137 := Tropic.X.NF.add q73 q126 (hintCast 1) q127 q133 q124 q136 (@Eq.refl (Hy ℝ) q127) q134 q125 q135
                                                                have q138 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q73) q124 q133
                                                                have q139 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q73) _ _ _ _ _ _ q123 q132 q138
                                                                have q140 := Tropic.X.NF.scale q73 q127 q81 q136 q136 0 1 0 0 rfl (@Tropic.Op.aliasEq q73 q81 _ (@Cash.NSARules.int_add _ _)) q137 q139
                                                                have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q150 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73))
                                                                let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) q130
                                                                have q152 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73))) q151 q124 q133 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) (@Cash.Proof.z (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73)) q148 q149 q150
                                                                let q188 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q73) q74 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))
                                                                have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q188 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q190 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q73) q133
                                                                have q191 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q73) _ _ _ _ _ q189 q190
                                                                have q192 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q73 q128 q74) (Tropic.X.NF.atom q73 q128) (Tropic.X.NF.atom q73 q74) q191
                                                                have q193 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q73 q128 q74) (@QN_cast _))
                                                                have q194 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q195 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) q188) q133 (@Cash.Proof.leaf (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) (⟨1, 0, 0⟩) q188) q151 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) (@Cash.Proof.z (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73)) q189 q194 q150
                                                                have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q188 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q199 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q73) q151
                                                                have q200 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨1, 0, 0⟩) q188) q151 (@Cash.Proof.leaf (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) q188) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) q151 q189 q199
                                                                have q204 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))) q151
                                                                have q228 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q73) _ _ _ _ _ q148 q190
                                                                exact fun (q1 : Probe) => have q250 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Gain) (q5 : Plot q4) => have q248 := (fun (q7 : Probe)
                                                                  (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℤ)) (q10 : Plot q9) => have q13 := (fun (q11 : NSA.Obj.El q7.obj) =>
                                                                  @instMulHy._proof_1 ℝ Real.instMul ((q4 (ieval q8 q11)).val) (|hintCast (val (entr (q9 q11)))|) :); have q14 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                  (Option Unit))) Transfer.Prog.empty q7 :); have q15 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q16 := (Plot.app (legal_val q7) (Plot.app
                                                                  (Plot.asLegal q5 q7) q15) :); have q17 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q7 :); have q20 := (fun (q18 : NSA.Obj.El q7.obj) =>
                                                                  @hintCast._proof_1 ℝ Real.instIntCast (val (entr (q9 q18))) :); have q22 := (fun (q21 : NSA.Obj.El q7.obj) => val._proof_1 (entr (q9 q21)) :);
                                                                  have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) q7 :); have q26 := (fun
                                                                  (q25 : NSA.Obj.El q7.obj) => entr._proof_2 (q9 q25) :); have q27 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 (@Transfer.Prog.plot_push q7 _ _ _ _ q9 q24 q10) :);
                                                                  have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1)) _ _ (fun i => entr (q9 i)) q24 q27 :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _
                                                                  (fun i => val (entr (q9 i))) q14 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q28) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q17 (fun i => hintCast (val (entr (q9 i))))
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q29) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q14 q16) q30 :);
                                                                  have q32 := (Plot.app (legal_mk q7) (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q31) :);
                                                                  have q63 : (∀ (q33 : NSA.Obj.El q7.obj), 0 ≤ (q4 (ieval q8 q33)).val * |hintCast (val (entr (q9 q33)))|) := (fun (q33 : NSA.Obj.El q7.obj) =>
                                                                  let q35 : (Hy ℝ) := hintCast (val (entr (q9 q33))); let q36 := (|q35| :); let q37 := ((q4 (ieval q8 q33)).val * q36 :); let q40 := (Tropic.Op.neg q39 q35 :);
                                                                  let q42 := (Tropic.Op.sub q39 q36 q35 :); let q43 := (Tropic.Op.sub q39 q36 q40 :);
                                                                  let q44 : (Tropic.Basis q39) := { base := 15, env := Tropic.fork q39 2 (Tropic.fork q39 0 (fun h => q40) (Tropic.fork q39 1 (fun h => q35) fun h => q41)) (Tropic.fork q39 3
                                                                  (fun h => q42) (Tropic.fork q39 4 (fun h => q36) fun h => q43)) }; have q45 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q39 q44 3 q42 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q39 q44 1 q35 15 rfl rfl) _ _ (Tropic.spot_intro q39 q44 4 q36 15 rfl rfl) (Tropic.Op.subRow q39 q36 q35) :); have q46 := (Tropic.Lin.radd _ _ _ _
                                                                  (Tropic.spot_intro q39 q44 5 q43 15 rfl rfl) _ _ (Tropic.spot_intro q39 q44 0 q40 15 rfl rfl) _ _ (Tropic.spot_intro q39 q44 4 q36 15 rfl rfl)
                                                                  (Tropic.Op.subRow q39 q36 q40) :); have q47 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q45) _ (Tropic.Lin.rzNeg _ _ _ q46) :); have q48 := (Tropic.Lin.radd _ _ _ _
                                                                  (Tropic.spot_intro q39 q44 0 q40 15 rfl rfl) _ _ (Tropic.spot_intro q39 q44 1 q35 15 rfl rfl) _ _ (Tropic.spot_intro q39 q44 2 q41 15 rfl rfl) (Tropic.Op.negRow q39 q35) :);
                                                                  have q49 := (Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q47) :); have q51 := (Tropic.Lin.ofGood q39 q44 true q36 false q41 (Tropic.Pack.spot
                                                                  (Nat.pow 15 2)) (Tropic.spot_intro q39 q44 2 q41 15 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus q39 q44 true q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 15 4))))))) q49 (Tropic.Pack.spot (Nat.pow 15 2)) q51 :); have q53 := (Tropic.Lin.ofGood _ _ true q36 false _ _ (Tropic.spot_intro q39 q44 3 q42 15 rfl rfl)
                                                                  (Tropic.Op.maxX q39 q35 q40) :); have q54 := (Tropic.Lin.ofGood q39 q44 true q36 false q43 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q39 q44 5 q43 15 rfl rfl)
                                                                  (Tropic.Op.maxY q39 q35 q40) :); have q55 := (Tropic.Lin.plus q39 q44 true q36 (Tropic.Pack.spot (Nat.pow 15 3)) q53 (Tropic.Pack.spot (Nat.pow 15 5)) q54 :);
                                                                  have q56 := (Tropic.Lin.plus q39 q44 true q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                                                  (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 2))) q52
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 5))) q55 :); have q60 := (Tropic.checked q39 q44 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                                  (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                                  (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2))) 15 rfl rfl :); have q62 := (fun
                                                                  (q34 : ¬0 ≤ q37) => have q59 := (fun (q57 : Tropic.Good q39 true false q36) => have q58 := (Tropic.Step.prod_sign q39 ((q4 (ieval q8 q33)).val) q36 q37 rfl false false
                                                                  (And.left (cost (q4 (ieval q8 q33)))) q57 :); (@q34 q58 :) :); (Tropic.Lin.finish q39 q44 true q36 false (Tropic.Pack.spot (Nat.pow 15 4))
                                                                  (Tropic.spot_intro q39 q44 4 q36 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                  (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot
                                                                  (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 5)))) q56 1 q60 q59 :) :); (Classical.byContradiction q62 :) :);
                                                                  have q64 := (@Plot.app _ _ _ _ _ _ _ _ q32 q63 (@plot_proof q7 _ q63) :);
                                                                  have q246 : (∀ (q65 : NSA.Obj.El q7.obj), Scale.Mod polish ((q4 (ieval q8 q65)).val * |hintCast (val (entr (q9 q65)))|)) := (fun (q65 : NSA.Obj.El q7.obj) => let q67 := ((q4
                                                                  (ieval q8 q65)).val :); let q68 := (val (entr (q9 q65)) :); let q69 : (Hy ℝ) := hintCast q68; let q70 := (|q69| :); let q71 := (q67 * q70 :);
                                                                  let q80 : (Hy ℝ) := hintCast |q68|; let q82 := (Tropic.Op.sub q73 q80 q81 :);
                                                                  let q83 : (Tropic.Basis q73) := { base := 15, env := Tropic.fork q73 3 (Tropic.fork q73 1 (Tropic.fork q73 0 (fun h => q75) fun h => q74) (Tropic.fork q73 2 (fun h => q79)
                                                                                                      fun h => Q 509000000)) (Tropic.fork q73 5 (Tropic.fork q73 4 (fun h => q71) fun h => q67) (Tropic.fork q73 6 (fun h => q70) fun h =>
                                                                  q82)) }; have q87 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q73 q83 2 q79 15 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q86) :);
                                                                  have q92 := (Tropic.Mag.weak _ _ _ q84 _ _ (Tropic.spot_intro q73 q83 1 q74 15 rfl rfl) _ _ (Tropic.spot_intro q73 q83 2 q79 15 rfl rfl) (Tropic.Step.cost_lb q73 q74) q91
                                                                  (Tropic.Mag.leftMark _ _ _ _ q86) :); have q93 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q73 _ _ _ (@Tropic.Mag.ofOne q73 _ _
                                                                  (@Tropic.spot_intro q73 _ 0 q75 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q87 _ q92) :); have q95 := (Tropic.checked q73 q83 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 15 1))))))) 15 rfl rfl :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 1 q74 15 rfl rfl) q94 q78 _ q93 q95 :); have q97 := (Tropic.spot_intro q73 q83 3 (Q 509000000) 15 rfl rfl :);
                                                                  have q98 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q76)
                                                                  (@Tropic.Mag.rightMark q73 q85 _ q77 (Tropic.Mag.rootMark q73 q85)) :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) _ _ q97 q76 q78 _ q98 (@Tropic.checked q73 q83 _ 15 rfl rfl) :); have q107 := (Tropic.Mag.ofOne _ _ _
                                                                  (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) :); have q108 := (Tropic.Mag.ofUnit _ _ q85 _ (Tropic.Mag.negUnit _ _ _ q107) :); have q141 := (Tropic.Op.aliasEq q73 q80 q70
                                                                  (Cash.NSARules.int_abs q68) :); let q142 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q73) q70 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73)) :);
                                                                  have q143 := (@Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q73) q142 :); have q144 := (@Cash.Proof.mLeaf _ (Tropic.X.NF.setup q73) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                  (⟨1, 0, 0⟩) q143 (@Eq.refl Bool true) :); let q145 := (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨1, 0, 0⟩) q142 :);
                                                                  have q146 := (Tropic.X.NF.scale q73 q70 q80 q145 q145 0 1 0 0 (@Eq.refl Bool true) q141 (Tropic.X.NF.atom q73 q70) q144 :); have q147 := (@Cash.Proof.azl (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) q145 :); have q153 := (@Cash.Proof.left0 _ (Tropic.X.NF.setup q73) _ _ _ _ _ q152 q147 :); have q154 := (Tropic.X.NF.sub _ _ _ _ _ _ _
                                                                  (Tropic.Op.subRow q73 q80 q81) q146 q140 q153 :); let q164 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q73) q69 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73)) :); have q165 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q166 := (@Cash.Proof.left0 _
                                                                  (Tropic.X.NF.setup q73) _ _ _ _ _ q165 q147 :); have q167 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q73 q70 q69) (Tropic.X.NF.atom q73 q70)
                                                                  (Tropic.X.NF.atom q73 q69) q166 :); let q168 := (Tropic.Op.neg q73 q69 :); have q169 := (Tropic.X.D.good _ true q82 false _ _ q167 (Tropic.Op.maxX q73 q69 q168) :);
                                                                  have q170 := (@Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q73) q164 :); have q171 := (@Cash.Proof.mLeaf _ (Tropic.X.NF.setup q73) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩)
                                                                  (⟨0, 1, 1⟩) q170 (@Eq.refl Bool true) :); have q172 := (@Cash.Proof.mLeaf _ (Tropic.X.NF.setup q73) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q143 rfl :);
                                                                  let q173 := (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 1⟩) q164 :); let q174 := (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨1, 0, 1⟩) q142 :);
                                                                  have q175 := (@Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q73) q173 q174 :); have q176 := (@Cash.Proof.mulR _ (Tropic.X.NF.setup q73) _ _ _ _ _ _ q171 q172 q175 :);
                                                                  have q177 := (@Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73)))
                                                                  (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q73) q173 q174) :); have q179 := (Tropic.X.NF.sub _ q89 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) _ _
                                                                  (Tropic.Op.negRow q73 q69) rfl (Tropic.X.NF.atom q73 q69) q165 :); have q180 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :);
                                                                  have q181 := (@Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨1, 0, 0⟩) q164) q145 (@Cash.Proof.leaf (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) q164) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) q145 q180 q147 :); have q182 := (Tropic.X.NF.sub _ _ _ _ _ _ _
                                                                  (Tropic.Op.subRow q73 q70 q168) (Tropic.X.NF.atom q73 q70) q179 q181 :); have q183 := (Tropic.X.D.good _ true q82 false _ _ q182 (Tropic.Op.maxY q73 q69 q168) :);
                                                                  have q184 := (@Cash.Proof.mLeaf _ (Tropic.X.NF.setup q73) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q170 rfl :); let q185 := (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73)
                                                                  (⟨1, 0, 1⟩) q164 :); have q186 := (@Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q73) q185 q174 :); have q187 := (@Cash.Proof.mulR _
                                                                  (Tropic.X.NF.setup q73) _ _ _ _ _ _ q184 q172 q186 :); have q196 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q82 _ _ _ q192 q193) q195 :);
                                                                  have q202 := (@Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q73) q185 q174) q151 :); have q205 := (@Cash.Proof.cLeaf (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) q164 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl :); have q206 := (@Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q142 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl :);
                                                                  have q207 := (@Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q73) q173 q174 q185 q174 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) q145 q145 q205 q206 q147 :);
                                                                  have q208 := (@Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩)
                                                                  (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))) q151) q145 :); have q209 := (@Cash.Proof.both _ (Tropic.X.NF.setup q73) _ _ _ _ _ _ _ q204 q207 q208 :);
                                                                  let q211 := (Tropic.Op.mul q73 q67 q82 :); have q213 := (Tropic.X.Map.weak q73 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (|q68|) (hnatCast cap + 1) :);
                                                                  have q214 := (@Iff.mp _ (Tropic.Good q73 true true q82) q213 (val_le (entr (q9 q65))) :); have q215 := (Tropic.Step.prod_sign q73 q67 q82 q211 (@Eq.refl
                                                                  (Hy ℝ) q211) false true (And.left (cost (q4 (ieval q8 q65)))) q214 :); have q224 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :);
                                                                  let q225 := (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) q142 :); have q226 := (@Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q73) (@Cash.Proof.node (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))) q151) q145 q136 q225 (@Cash.Proof.z
                                                                  (Hy ℝ) (Tropic.X.NF.setup q73)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q73)) q152 q224 q150 :); have q229 := (@Cash.Proof.aj
                                                                  (Hy ℝ) (Tropic.X.NF.setup q73) q133 q225 :); have q230 := (@Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q73) q136 q225 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73)
                                                                  (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q73))) q133 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q73) q133 q225) q228 q229 :);
                                                                  have q232 := (Tropic.X.D.good _ false q70 true _ _ q192 (@Iff.mp _ _ (@Tropic.Op.eqSub q73 q128 q74) (@QN_cast _)) :); have q234 := (@Cash.Proof.azl (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) q225 :); have q235 := (@Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q73) q133 q225 q151 (@Cash.Proof.z (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73)) q225 q194 q234 :); have q237 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q73) q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q245 := (fun
                                                                  (q66 : ¬Scale.Mod polish q71) => have q102 := (fun (q100 : Tropic.Good q73 false false q67) => Tropic.Step.cmp_z q73 q77 q71 q75 q66
                                                                  (Tropic.Step.prod_left q73 q67 q70 q71 rfl q100) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q73 q83 5 q67 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) (And.right (cost (q4 (ieval q8 q65)))) q102 (@Tropic.Mag.rightMark q73 q85 _ q77 (Tropic.Mag.rootMark q73 q85)) :);
                                                                  have q104 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q73 q83 q85 _ (@Tropic.Mag.ofMul q73 q83 q67 _ (@Tropic.spot_intro q73 q83 5 q67 15 rfl rfl) q70 _
                                                                  (@Tropic.spot_intro q73 q83 6 q70 15 rfl rfl) q71 _ (Tropic.spot_intro q73 q83 4 q71 15 rfl rfl) rfl (@Tropic.Step.cmp_z q73 q77 q71 q75 q66))) _ q103 :);
                                                                  have q109 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q73 q83 5 q67 15 rfl rfl) _ _ (Tropic.spot_intro q73 q83 6 q70 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 4 q71 15 rfl rfl) (@Eq.refl (Hy ℝ) q71) (Tropic.Step.cmp_z q73 q77 q71 q75 q66) :); have q110 := (Tropic.Mag.ofUnit q73 q83 q85 (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) q109 :); have q113 := (fun
                                                                  (q111 : Tropic.Good q73 false false q70) => Tropic.Step.cmp_z q73 q77 q71 q75 q66 (Tropic.Step.prod_right q73 q67 q70 q71 rfl q111) :); have q118 := (fun
                                                                  (q106 : Tropic.Cmp q73 q84 q70 q75) => have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q73 q83 6 q70 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) q106 q113 (Tropic.Mag.leftMark _ _ _ _ q86) :); have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q110) _
                                                                  (Tropic.Mag.plus _ _ _ _ q103 _ q114) :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 4 q71 15 rfl rfl) q66 q78 _ q115 (@Tropic.checked q73 q83 _ 15 rfl rfl) :); have q117 := (Tropic.Mag.joinOut _ _ _ _
                                                                  (Tropic.Mag.joinOut _ _ _ _ q96 q99) q116 :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.X.D.small _ false _ true q75 _ (Tropic.X.NF.one q73) q118 :);
                                                                  have q223 := (fun (q155 : Tropic.Cmp q73 q84 q70 q82) => have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q73 q83 6 q70 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 7 q82 15 rfl rfl) q155 q113 (Tropic.Mag.leftMark _ _ _ _ q86) :); have q162 := (fun (q158 : Tropic.Cmp q73 q84 q82 q75) =>
                                                                  have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q110) _ (@Tropic.Mag.plus q73 q83 q85 _ q103 _ (@Tropic.Mag.plus q73 q83 q85 _ q156 _
                                                                  (@Tropic.Mag.weak q73 q83 q85 q84 q82 _ (Tropic.spot_intro q73 q83 7 q82 15 rfl rfl) q75 _ (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) q158
                                                                  (Tropic.Step.cmp_link _ _ _ _ q155 q113) (Tropic.Mag.leftMark _ _ _ _ q86)))) :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) _ _ (Tropic.spot_intro q73 q83 4 q71 15 rfl rfl) q66 q78 _ q159 (@Tropic.checked q73 q83 _ 15 rfl (@Eq.refl Bool true)) :);
                                                                  have q161 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q99) q160 :); (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.X.D.small _ true _ true q75 _
                                                                  (Tropic.X.NF.one q73) q162 :); have q178 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q163 q120) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q169 q176) q177 :);
                                                                  have q217 := (fun (q157 : ¬Tropic.Cmp q73 q84 q82 q74) => have q198 := (Tropic.X.D.small q73 true q82 true q74 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q73)
                                                                  (⟨1, 0, 0⟩) q188) (Tropic.X.NF.atom q73 q74) q157 :); have q201 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q198 q197) q196 q200 :);
                                                                  have q203 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q183 q187) q201 q202 :); have q210 := (Tropic.X.D.donePos _ _ _ _
                                                                  (Tropic.X.D.plus _ _ _ _ _ _ q178 q203 q209) q154 :); have q212 := (Tropic.Step.prod_sign q73 q67 q82 q211 (@Eq.refl (Hy ℝ) q211) false false (And.left (cost (q4
                                                                  (ieval q8 q65)))) q210 :); (Tropic.Step.prod_nz q73 q67 q82 q211 (@Eq.refl (Hy ℝ) q211) q102 (Tropic.Step.cmp_link _ _ _ _ q155 q113)
                                                                  (Tropic.Step.sign_zero q73 q211 q212 q215) :) :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q73 q83 7 q82 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 1 q74 15 rfl rfl) (Classical.byContradiction q217) (Tropic.Step.cmp_link _ _ _ _ q155 q113) (Tropic.Mag.leftMark _ _ _ _ q86) :);
                                                                  have q219 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q156 _ q218) :); have q220 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q73 q83 q85 _ q110 _
                                                                  (@Tropic.Mag.plus q73 q83 q85 _ q103 _ q87)) _ q219 :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) _ _
                                                                  (Tropic.spot_intro q73 q83 4 q71 15 rfl rfl) q66 q78 _ q220 (@Tropic.checked q73 q83 _ 15 rfl (@Eq.refl Bool true)) :); have q222 := (Tropic.Mag.joinOut _ _ _ _
                                                                  (Tropic.Mag.joinOut _ _ _ _ q96 q99) q221 :); (Tropic.Mag.finish _ _ q222 :) :); have q227 := (Tropic.X.D.negate _ _ _ _ _
                                                                  (Tropic.X.D.small _ false _ true _ _ q154 q223) q226 :); have q231 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q119 q120) q227 q230 :); have q240 := (fun
                                                                  (q105 : ¬Tropic.Cmp q73 q84 q70 q74) => have q233 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q73 _ q70 _ _ (@Tropic.X.D.small q73 _ q70 _ q74 _
                                                                  (Tropic.X.NF.atom q73 q74) q105) q197) (Tropic.X.D.negate _ _ _ _ _ q232 q195) q200 :); have q236 := (Tropic.X.D.plus q73 false q70 (@Cash.Proof.node (Hy ℝ)
                                                                  (Tropic.X.NF.setup q73) q133 q225) q151 q225 q231 q233 q235 :); have q238 := (Tropic.X.D.doneNeg q73 false q70 q225 q145 q236 (Tropic.X.NF.atom q73 q70) q237 :);
                                                                  (Tropic.Step.cmp_z q73 q77 q71 q75 q66 (Tropic.Step.prod_right q73 q67 q70 q71 rfl q238) :) :); have q241 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                  (Tropic.spot_intro q73 q83 6 q70 15 rfl rfl) _ _ (Tropic.spot_intro q73 q83 1 q74 15 rfl rfl) (Classical.byContradiction q240) q113 (Tropic.Mag.leftMark _ _ _ _ q86) :);
                                                                  have q242 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.plus _ _ _ _ q92 _ q241) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q73 q83 0 q75 15 rfl rfl) _ _ (Tropic.spot_intro q73 q83 4 q71 15 rfl rfl) q66 q78 _ (Tropic.Mag.plus _ _ _ _ q104 _ q242)
                                                                  (@Tropic.checked q73 q83 _ 15 rfl (@Eq.refl Bool true)) :); have q244 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q99) q243 :);
                                                                  (Tropic.Mag.finish _ _ q244 :) :); (Classical.byContradiction q245 :) :); (@Plot.app _ _ _ _ _ _ _ _ q64 q246 (@plot_proof q7 _ q246) :) :); (@plot_fun q2 (fun i =>
                                                                  NSA.Obj.El (fixed ℤ)) (fun i x => Gain) q6 q6 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawInternalSpaceDyn) (fun i x =>
                                                                  { val := (q4 i).val * |hintCast (val (entr x))|, nn := stepGain._proof_1 (q4 i) x, small := stepGain._proof_2 (q4 i) x }) q248 :) :);
                                                                  (@plot_fun q1 (fun i => Gain) (fun i x => NSA.Obj.El (fixed ℤ) → Gain) q6 (Space.hom q6 q6) (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i g x =>
                                                                     { val := g.val * |hintCast (val (entr x))|, nn := stepGain._proof_1 g x, small := stepGain._proof_2 g x }) q250 :))

def turn (s : Bit) (x : ℤˢ) := side (entr x) s

theorem legal_turn : Legal turn := by unfold turn; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (legal_side J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin
                                        (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ => ⟨min (Int.toNat (ρ.2 + ↑ρ.1.2)) (ρ.1.2 + ρ.1.2), entr._proof_1 ρ⟩) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (legal_auto
                                        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) J_1) a_1))) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))

theorem stepGain_val {x : ℤˢ} (g : Gain) (h : |x| ≤ cap) :
    (stepGain g x).val = g.val * |(x:ℝˢ)| := by
  simp [stepGain,val_entr h]

namespace Deck
variable (d : Deck E)

/-- Active-bank linear program, true units then scaled by g. -/
def line (g : Gain) (v : Weights) (s : Bit) (j : ℕˢ) :=
  (g*cool).on (d.path live (linear v) s j)

/-- Program summand, positive multiple (or zero) of a signed singleton. -/
def cell (g : Gain) (v : Weights) (s : Bit) (i : Bank) :=
  (stepGain g (v i)).on (d.X (ipair live i) (turn s (v i)))

theorem legal_line : Legal d.line := by unfold line; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (legal_on J_3) (Plot.app (Plot.app
                                          (legal_mul J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                          (legal_auto cool J_3))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_path d J_3) (legal_auto live J_3)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → ℤ)) (fun ρ =>
  Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ i => ⟨min (Int.toNat (ρ.2 i + ↑ρ.1.2)) (ρ.1.2 + ρ.1.2), linear._proof_1 ρ i⟩) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℤ) (legal_auto
  (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)
theorem legal_cell : Legal d.cell := by unfold cell; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (legal_on J_3) (Plot.app (Plot.app
                                          (legal_stepGain J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                          (Plot.app (Plot.app (Plot.app (legal_ieval J_3) (legal_auto Bank J_3)) (legal_auto (fixed ℤ) J_3)) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3))) (Plot.app (Plot.app (legal_X d J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
  ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit
  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) live) J_3) a_3))) (Plot.app (Plot.app
  (legal_turn J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_3) (legal_auto Bank J_3)) (legal_auto (fixed ℤ) J_3)) (Plot.app
  (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3)))

theorem line_run (g v s j) : d.line g v s j = g.on (d.run live v s j) := by
  rw [line,mul_on,run]

theorem line_beam (g v s j) :
    d.bay.Beam (d.line g v s j) (d.line g v (rev s) j) :=
  (g*cool).beam (d.path_wave ..).beam

theorem cell_span (g v s i) : d.bay.Span (d.cell g v s i) :=
  Gain.span _ (d.X_beam ..).span

theorem cell_eq (g v s) :
    d.cell g v s = fun i => (g*cool).on (d.atom live (linear v) s i) := by
  funext i
  unfold cell atom turn a X
  rw [linear_apply]
  set R := d.x _ _
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore (Obj.Flag.rescore (R.val w) (curve cool G).run (curve cool G).mono (curve cool G).mod (curve cool G).legal) (curve (stepGain g (ieval v i)) G).run (curve (stepGain g
     (ieval v i)) G).mono (curve (stepGain g (ieval v i)) G).mod (curve (stepGain g (ieval v i)) G).legal = Obj.Flag.rescore (Obj.Flag.rescore (R.val w) (dial G (entr (ieval v i)) s).run (dial G (entr (ieval v i)) s).mono (dial G (entr
     (ieval v i)) s).mod (dial G (entr (ieval v i)) s).legal) (curve (g * cool) G).run (curve (g * cool) G).mono (curve (g * cool) G).mod (curve (g * cool) G).legal from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (on (stepGain g (ieval v i)) (on cool R)).val w = (on (g * cool) (Ray.bend R (dial G (entr (ieval v i)) s))).val w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve (stepGain g (ieval v i)) G).run ((curve cool G).run x) = (curve (g * cool) G).run ((dial G (entr (ieval v i)) s).run x) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve cool G)) (@Curve.mod G (curve cool G)) (@Curve.legal G (curve cool G))
                                                have q3 := @Curve.legal G (curve (stepGain g (ieval v i)) G)
                                                have q4 := Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve (stepGain g (ieval v i)) G)) (@Curve.mod G (curve (stepGain g (ieval v i)) G)) q3
                                                have q5 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G (entr (ieval v i)) s)) (@Curve.mod G (dial G (entr (ieval v i)) s)) (@Curve.legal G (dial G (entr (ieval v i)) s))
                                                have q6 := Obj.Stage.Eval.rescore q5 _ (@Curve.mono G (curve (g * cool) G)) (@Curve.mod G (curve (g * cool) G)) (@Curve.legal G (curve (g * cool) G))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q4 q6)) q0))
  intros; simp [curve,dial,effect,stepGain]; ring

variable {d}

theorem Plays.line (p : d.Plays) (g v s) :
    Fold (peak G) (d.cell g v s) (d.line g v s) := by
  rw [d.cell_eq]
  exact Gain.fold _ (p.fold ..)

theorem Plays.sheet (p : d.Plays) (g v s) :
    d.bay.Score (d.cell g v s) (d.line g v s N) :=
  (p.line ..).score smallCard (fun _ => d.cell_span ..)

theorem cell_zero (d : Deck E) (g) {v} (s i) (z : v i = 0) :
    d.cell g v s i = 0 := by
  rw [cell,z]
  set R := d.X _ _
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore (R.val w) (curve (stepGain g 0) G).run (curve (stepGain g 0) G).mono (curve (stepGain g 0) G).mod (curve (stepGain g 0) G).legal = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (on (stepGain g 0) R).val w = Ray.val 0 w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve (stepGain g 0) G).run x = 0 from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (stepGain g 0) G)) (@Curve.mod G (curve (stepGain g 0) G)) (@Curve.legal G (curve (stepGain g 0) G))
                                                have q3 := @Obj.Stage.Eval.zero G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q3)) q0))
  intros; simp [curve,stepGain,val_entr (x:=0) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q3 := fixed ℝ
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Q 503600000
                                                    let q7 : (Hy ℝ) := hintCast 0
                                                    let q8 := |q7|
                                                    let q9 := Tropic.Op.sub q5 q8 q7
                                                    let q10 := Tropic.Step.zero q5
                                                    have q11 := Tropic.Op.aliasEq q5 q7 q10 Cash.NSARules.int_zero
                                                    have q12 := @Cash.Proof.mzr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                      (Tropic.X.NF.setup q5)))
                                                    have q13 := Tropic.X.NF.scale q5 q10 q7 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) 0 1 0 0 rfl q11 rfl q12
                                                    let q14 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                    let q15 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14
                                                    have q16 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                                                    have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q7) (Tropic.X.NF.atom q5 q8) q13 q16
                                                    have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let q20 : (Hy ℝ) := hintCast |0|
                                                    let q21 : (Hy ℝ) := hintCast (hnatCast cap)
                                                    have q22 := Tropic.Op.aliasEq q5 q20 q8 (Cash.NSARules.int_abs 0)
                                                    have q23 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14
                                                    have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                    have q25 := Tropic.X.NF.scale q5 q8 q20 q15 q15 0 1 0 0 rfl q22 (Tropic.X.NF.atom q5 q8) q24
                                                    let q26 : (Hy ℝ) := hnatCast (QN 503600000)
                                                    have q27 := Tropic.Op.aliasEq q5 q21 q26 (Cash.NSARules.int_nat cap)
                                                    let q28 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                    have q29 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28
                                                    have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                                    let q31 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28
                                                    have q32 := Tropic.X.NF.scale q5 q26 q21 q31 q31 0 1 0 0 (@Eq.refl Bool true) q27 (Tropic.X.NF.atom q5 q26) q30
                                                    have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q34 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                                                    have q35 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28) q15 q31 (@Cash.Proof.z (NSA.Obj.El q3)
                                                      (Tropic.X.NF.setup q5)) q15 q33 q34
                                                    have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q21) q25 q32 q35
                                                    have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                      (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q42 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31
                                                    let q43 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                      (Tropic.X.NF.setup q5)))
                                                    have q44 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31 q43 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
                                                      (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q31 q41 q42
                                                    have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q6) (Tropic.X.NF.atom q5 q26) (Tropic.X.NF.atom q5 q6) q44
                                                    have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q26 q6) (@QN_cast _))
                                                    have q47 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15 q43
                                                    have q48 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q15)
                                                    have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q33 q47 q48
                                                    have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q52 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43
                                                    have q53 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q15 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q14) (@Cash.Proof.z (NSA.Obj.El q3)
                                                      (Tropic.X.NF.setup q5)) q43 q51 q52
                                                    have q59 := fun (q57 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _ (@Q_large _))
                                                      (Tropic.Step.of_zero q5 q6 true q57)
                                                    let q60 := Tropic.Op.neg q5 q7
                                                    have q61 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                    have q62 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q7) rfl q13 q61
                                                    have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q60) (Tropic.X.NF.atom q5 q8) q62 q16
                                                    have q64 := Tropic.X.D.good _ true q9 false _ _ q63 (Tropic.Op.maxY q5 q7 q60)
                                                    have q70 := fun (q1 : @Not (@LE.le (Hy ℤ) _ (|0|) (hnatCast cap))) => have q39 := (fun (q37 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q20 q21)) => q1 (@Iff.mpr _ _
                                                      (@Tropic.X.Map.weak q5 _ _ _ _) (@Tropic.Step.sign_cover q5 _ q37)) :); have q40 := (Tropic.X.D.good _ _ q6 _ _ _ q36 (Classical.byContradiction q39) :);
                                                      have q50 := (Tropic.X.D.plus _ _ _ _ _ _ q40 (Tropic.X.D.good _ _ q6 _ _ _ q45 q46) q49 :); have q56 := (fun (q2 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q9) =>
                                                      have q19 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q17 q2) q18 :); have q54 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q19 q50 q53)
                                                      (Tropic.X.NF.atom q5 q6) q41 :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _ (@Q_large _)) q54 :) :);
                                                      have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 :); have q66 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q8 q60) true (Tropic.Op.maxComp q5 q7 q60 q65) :);
                                                      have q67 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q63 q66) q18 :); have q68 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q64 q17)
                                                      (Tropic.X.D.doneNeg _ _ _ _ _ q67 q17 q51) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 q68 :)
                                                    exact Classical.byContradiction q70))]

/-- Can stop once coefficients vanish. -/
theorem Plays.finish (p : d.Plays) (g v s) {n} (le : n ≤ N)
    (short : ∀ i, n ≤ hval i → v i = 0) :
    d.line g v s N ≈ᵣ[peak G] d.line g v s n := by
  have y := (p.line g v s).score_at smallCard (fun _ => d.cell_span ..) n le
  have eq : Fold.mask (d.cell g v s) n = d.cell g v s := by
    funext i; unfold Fold.mask; split
    · rfl
    · symm; exact cell_zero d _ _ _ (short i (le_of_not_gt (by assumption)))
  rw [eq] at y
  exact Bay.match_values (p.sheet g v s) y (fun _ _ => by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 qi2 _
                                                           have q2 := @instSmallBankOfDeep _ qi1
                                                           let q3 := (Scale.sum fun i => Ray.pair (cell d g v s i) qi2) - Scale.sum fun j => Ray.pair (cell d g v s j) qi2
                                                           have q4 := @Scale.instIsStrictOrderedRingR G
                                                           let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                                           have q6 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q3) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) qi2 }) 0 q3 5 rfl rfl
                                                           have q7 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q3) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) qi2 }) 1 (Scale.sum fun i => Ray.pair
                                                             (cell d g v s i) qi2) 5 rfl rfl
                                                           have q8 := Tropic.Op.subRow q5 (Scale.sum fun i => Ray.pair (cell d g v s i) qi2) (Scale.sum fun i => Ray.pair (cell d g v s i) qi2)
                                                           have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 q8)
                                                           let q11 := Tropic.Step.one q5
                                                           have q15 := fun (q13 : Tropic.Good q5 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q13)
                                                           have q17 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q3) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) qi2 }) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) (Tropic.Pack.swap
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0))) 1))) 5 rfl rfl
                                                           have q18 := Tropic.Lin.ofZero q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q3) fun h => Scale.sum fun i => Ray.pair (cell d g v s i) qi2 }) false q3 (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q9
                                                           have q20 := fun (q1 : ¬AlmostEq (peak G) (Scale.sum fun i => Ray.pair (cell d g v s i) qi2) (Scale.sum fun j => Ray.pair (cell d g v s j) qi2)) => have q12 := (fun
                                                             (q10 : ¬Tropic.Cmp q5 (Scale.res G (Scale.v polish)) q11 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q16 := (Tropic.Step.cmp_link _ _ _ _
                                                             (Classical.byContradiction q12) q15 :); (Tropic.Lin.finish _ _ _ _ true _ q6 _ q18 0 q17 q16 :)
                                                           exact Classical.byContradiction q20))

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
