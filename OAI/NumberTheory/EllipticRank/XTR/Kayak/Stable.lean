-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Run

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

def dust (r : G.R) := r / (G.res cols)^8

private theorem union_assoc (S T U : Mask) : S ∪ T ∪ U = S ∪ (T ∪ U) := by
  exact HFinset.ext (by simp [or_assoc])


namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem root_le : root ≤ G := root_le_ledger.trans h.charge.coarse

set_option maxHeartbeats 4000000 in
theorem dust_pos : 0 < dust r := by unfold dust; (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Hy ℝ) := hnatCast cols
                                                  let q3 := Scale.res G q2
                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                  let q7 := Tropic.Step.one q6
                                                  let q9 := Slack 700000000
                                                  let q10 := Tropic.Step.zero q6
                                                  have q12 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 q10 q9) (@And.left _ _ (@Slack_growth _))
                                                    (Tropic.Step.of_zero q6 q9 true q8)
                                                  have q13 := Tropic.Step.cmp_link q6 (Scale.v root) q9 q7 (@And.right _ _ (@SlackS_cmp _)) q12
                                                  let q14 := Scale.R.val q3
                                                  let q15 := q2 - q14
                                                  let q16 := Tropic.Step.cost q6 (hnatCast Current.base)
                                                  let q17 : (Hy ℝ) := hnatCast Current.base ^ 100
                                                  let q18 := Tropic.Step.cost q6 (Scale.v root)
                                                  have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q20 : (Tropic.Basis q6) := { base := 409, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => q16)) (Tropic.fork q6 4
                                                                                     (Tropic.fork q6 3 (fun h => hnatCast Current.base) fun h => q17) (Tropic.fork q6 5 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q17))) (Tropic.fork q6 10
                                                    (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (hnatCast Current.base) q9) fun h => q9) (Tropic.fork q6 9 (fun h => q18) fun h => Scale.v root)) (Tropic.fork q6 12
                                                    (Tropic.fork q6 11 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v root)) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q9) fun h => q14))) }
                                                  have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl)
                                                  have q22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q21)
                                                  have q23 := Tropic.spot_intro q6 q20 3 (hnatCast Current.base) 409 rfl rfl
                                                  let q25 := Tropic.Step.two q6
                                                  have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q9 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                  have q28 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q21)
                                                  have q33 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q21
                                                  have q35 := fun (q26 : Tropic.Cmp q6 q25 (Tropic.Step.cost q6 q9) q7) => have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q6 q20 _ q25 _ _
                                                    (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q7 _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q26 (@Tropic.Step.cmp_link q6 q25 q9 _ (@Tropic.Step.cost_lb q6 q9) q12)
                                                    (@Tropic.Mag.twoMark q6 _)) :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) _ q29 (@Tropic.checked q6 q20 _ 409 rfl rfl) :);
                                                    have q31 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q6 q20 _ q25 q9 _
                                                    (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) (@Tropic.Step.cost_lb q6 q9) q12 (@Tropic.Mag.twoMark q6 _)) :);
                                                    have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) q27 q13 _ (Tropic.Mag.plus _ _ _ _ q33 _ q32)
                                                    (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :)
                                                  have q36 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q21)
                                                  have q39 := fun (q37 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                                                  have q45 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 7 _ 409 rfl rfl) q9 _
                                                    (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _ q23 (@Tropic.Op.subRow q6 _ q9)))
                                                  have q46 := Tropic.spot_intro q6 q20 7 (Tropic.Op.sub q6 (hnatCast Current.base) q9) 409 rfl rfl
                                                  have q47 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) base_cast)
                                                  have q50 := fun (q44 : ¬Tropic.Cmp q6 q25 q9 (hnatCast Current.base)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3)))
                                                    (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q44) (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q46 q47) :);
                                                    (Tropic.Lin.finish q6 q20 true q9 true (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Pack.spot (Nat.pow 409 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 409 3))) (Tropic.Pack.spot (Nat.pow 409 7)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) (@Iff.mp _ _
                                                    (Tropic.Op.ltNot q6 q10 q9) (@And.left _ _ (@Slack_growth _))) :)
                                                  have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q12
                                                  have q52 := Tropic.Mag.weak _ _ _ q25 _ _ q23 _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) (Tropic.Step.cost_lb q6 (hnatCast Current.base)) q51 (Tropic.Mag.rootMark q6 q25)
                                                  have q53 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _ q23 (Classical.byContradiction q50) q12 (Tropic.Mag.rootMark q6 q25)
                                                  have q59 := fun (q24 : Tropic.Cmp q6 q25 q16 q7) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q24 q39 (Tropic.Mag.rootMark q6 q25) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q6 q20 _ 409 rfl rfl) :); have q42 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) q41 :);
                                                    have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q20 q25 q25 _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl)
                                                    (@Tropic.Step.cost_ub q6 q9 q35) (@Tropic.Step.cmp_link q6 q25 q9 _ (@Tropic.Step.cost_lb q6 q9) q12) (@Tropic.Mag.rootMark q6 q25)) _ q42 :); have q54 := (Tropic.Mag.plus _ _ _ _ q43 _
                                                    (Tropic.Mag.plus _ _ _ _ q52 _ q53) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) _ q54 (@Tropic.checked q6 q20 _ 409 rfl rfl) :);
                                                    have q56 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q55 :); have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q21) _ q56 :);
                                                    have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q35 q13 _ q57
                                                    (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
                                                  have q60 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) _ _ q23 (Tropic.Step.cost_ub _ _ q59) q39 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                  have q61 := Tropic.spot_intro q6 q20 10 (Scale.v root) 409 rfl rfl
                                                  have q63 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.rscale q6 q20 _ _ (@Tropic.spot_intro q6 q20 11 _ 409 rfl rfl) q7 _
                                                    (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 12 _ 409 rfl rfl) _ _ q61 _ _
                                                    (@Tropic.spot_intro q6 q20 11 _ 409 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                  have q64 := Tropic.spot_intro q6 q20 12 (Tropic.Op.sub q6 2 (Scale.v root)) 409 rfl rfl
                                                  have q65 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                                  have q68 := fun (q62 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q61 q62) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q64 q65) :);
                                                    (Tropic.Lin.finish q6 q20 true q7 true (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 409 12)) (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q66) 1 (@Tropic.checked q6 q20 _ 409 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                  have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                                  have q70 := Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) (root_le h) (Tropic.Step.cmp_link _ q25 _ _ q69 q13) (Tropic.Mag.rootMark q6 (Scale.v G))
                                                  have q74 := fun (q72 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q72)
                                                  have q83 := fun (q71 : Tropic.Cmp q6 q25 q18 q7) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q71 q74 (Tropic.Mag.rootMark q6 q25) :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q36 _ q75) (@Tropic.checked q6 q20 _ 409 rfl rfl) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) _ _
                                                    (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q20 q25 q25 _ _
                                                    (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 8 q9 409 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q35) (@Tropic.Step.cmp_link q6 q25 q9 _
                                                    (@Tropic.Step.cost_lb q6 q9) q12) (Tropic.Mag.rootMark q6 q25)) _ q77 :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q36 _ q78) (@Tropic.checked q6 q20 _ 409 rfl rfl) :); have q80 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q79 :);
                                                    have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q21) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 q20 13 _ 409 rfl rfl) q35 q13 _ q81 (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
                                                  have q84 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _ _ q61 (Tropic.Step.cost_ub _ _ q83) q74 (Tropic.Mag.twoMark q6 (Scale.v G))
                                                  have q85 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q70 _ q84)
                                                  have q86 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 9 q18 409 rfl rfl) _ q85 (@Tropic.checked q6 q20 _ 409 rfl rfl)
                                                  have q87 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) (@And.right _ _ root_cmp) q51 q86
                                                  have q88 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q60 _ q87)
                                                  have q89 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 409 rfl rfl) _ q88 (@Tropic.checked q6 q20 _ 409 rfl rfl)
                                                  have q90 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) q89
                                                  have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q90 100)
                                                  have q94 := Tropic.spot_intro q6 q20 6 (Tropic.Op.sub q6 q2 q17) 409 rfl rfl
                                                  have q95 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q17) cols_cast)
                                                  have q100 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ q94 q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q2 _
                                                    (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q17)))
                                                  have q102 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q17) cols_cast)
                                                  have q106 := fun (q104 : Tropic.Good q6 true true q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl)
                                                    (@Tropic.Step.sign_zero q6 q17 (@Tropic.Step.pow_even q6 _ q17 50 rfl) q104))
                                                  have q108 := fun (q99 : ¬Tropic.Cmp q6 q25 q17 q2) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) q99 :);
                                                    have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) q101 (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q94 q102) :);
                                                    (Tropic.Lin.finish q6 q20 true q17 true (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 409 5))) (Tropic.Pack.spot (Nat.pow 409 6)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q103) 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) q106 :)
                                                  have q111 := fun (q109 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl) q109)
                                                  have q114 := fun (q98 : Tropic.Good q6 true true q2) => have q112 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast cols) q98 :);
                                                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q111 q112 :)
                                                  have q116 := fun (q92 : ¬Tropic.Cmp q6 q25 q2 q17) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q92 :);
                                                    have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6)))
                                                    (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q94 q95) :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q2 _ (@Tropic.Lin.radd q6 q20 _ _
                                                    (@Tropic.spot_intro q6 q20 6 _ 409 rfl rfl) q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q2 _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q17))) _ q96 :);
                                                    (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6))))) q97 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) q114 :)
                                                  have q117 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q111
                                                  have q118 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) (Classical.byContradiction q116) q117
                                                    (Tropic.Mag.twoMark q6 (Scale.v G))
                                                  have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofPow q6 q20 _ _ q23 q17 _ (@Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) 100 rfl q51)) _ q118
                                                  have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q25 _ _ q23 q16 _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl) (Tropic.Step.cost_lb q6
                                                    (hnatCast Current.base)) q51 (Tropic.Mag.twoMark q6 (Scale.v G))) 100) _ q119
                                                  have q122 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl) _ _
                                                    (@Tropic.spot_intro q6 _ 5 q2 409 rfl rfl) q4 q13 _ (Tropic.Mag.plus _ _ _ _ q91 _ q120) (@Tropic.checked q6 q20 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
                                                  have q123 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q122)
                                                  have q124 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q123
                                                  have q126 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 14 q14 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl)
                                                    (Tropic.Op.subRow q6 q2 q14)
                                                  have q127 := Tropic.Lin.rzPlus _ _ _ q126 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ q94 q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) q2 _
                                                    (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q17)))
                                                  let q129 := q14 ^ 8
                                                  let q130 := Tropic.Op.inv q6 q129
                                                  have q133 := fun (q131 : Tropic.Good q6 false false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q6 true true
                                                    (Scale.R.val r)) (Tropic.Op.ltNot q6 q10 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.of_zero q6 (Scale.R.val r) true q131)
                                                  have q136 := fun (q134 : ¬Tropic.Good q6 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q6 true true
                                                    (Scale.R.val r)) (Tropic.Op.ltNot q6 q10 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ q134)
                                                  let q137 := Scale.R.val r / Scale.R.val (q3 ^ 8)
                                                  have q138 := Tropic.Step.prod_sign q6 (Scale.R.val r) q130 q137 (Tropic.Op.divRow q6 (Scale.R.val r) q129) false false (Classical.byContradiction q136) (@Iff.mpr _ _
                                                    (@Tropic.Step.inv_good q6 q129 q130 rfl _ _) (@Tropic.Step.pow_even q6 q14 q129 4 rfl))
                                                  have q154 := Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.scaleLB q6 q20 _ _ _ (Tropic.spot_intro q6 q20 2 q16 409 rfl rfl)) 100) _
                                                    (@Tropic.Mag.times q6 q20 _ _ q60 100))
                                                  have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (Classical.byContradiction q108) q111
                                                    (Tropic.Mag.twoMark q6 (Scale.v G))
                                                  have q161 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0)))))
                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) 1))) 409 rfl rfl
                                                  have q166 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 2)) 100) (Tropic.Pack.times (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 409 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 2)))) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 409 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 409 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))))) 409 rfl rfl
                                                  have q168 := fun (q1 : (¬0 < r / q3 ^ 8 :)) => have q141 := (fun (q139 : ¬Tropic.Good q6 true true q137) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _
                                                    (@Tropic.Op.ltNot q6 q10 q137) q139)) :); have q142 := (Tropic.Step.sign_zero _ _ q138 (Classical.byContradiction q141) :); have q144 := (fun (q128 : ¬Tropic.Good q6 false false q130) =>
                                                    Tropic.Step.prod_nz q6 (Scale.R.val r) q130 q137 (Tropic.Op.divRow q6 (Scale.R.val r) q129) q133 q128 q142 :); have q145 := (Iff.mp (@Tropic.Step.inv_good q6 _ _ rfl _ _)
                                                    (Classical.byContradiction q144) :); have q146 := (@Iff.mp (Tropic.Good q6 false false q129) (Tropic.Good q6 false false q14) (@Tropic.Step.pow_zero_link q6 q14 _ 7 rfl) q145 :);
                                                    have q147 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q20 14 q14 409 rfl rfl) (Tropic.Step.of_zero q6 q14 true q146) :); have q148 := (Tropic.Lin.plus _ _ _ _ _
                                                    (Tropic.Lin.ofZero _ _ true q17 _ q127) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) q147 :); have q152 := (fun (q125 : ¬Tropic.Promo q6 true q17 q15) =>
                                                    have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) q125 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 409 0))) q149 (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q94 q102) :); (Tropic.Lin.finish q6 q20 true q17 true (Tropic.Pack.spot (Nat.pow 409 4))
                                                    (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot
                                                    (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot
                                                    (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 409 0))) (Tropic.Pack.spot (Nat.pow 409 6)))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q150) 0 (@Tropic.checked q6 q20 _ 409 rfl rfl) q106 :) :);
                                                    have q153 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q152) :); have q157 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q20 14 q14 409 rfl rfl)
                                                    (Tropic.Step.of_zero q6 q14 true q146) :); have q163 := (fun (q156 : ¬Tropic.Cmp q6 q25 q2 q15) => have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) q156 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) q157 (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 409 0))) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q2 _ q126) _ q159 :); (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot
                                                    (Nat.pow 409 5)) (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 409 0))))) q160 0 q161 q114 :) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 q2 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl)
                                                    (Classical.byContradiction q163) q117 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.negUnit q6 q20 _
                                                    (@Tropic.Mag.ofPow q6 q20 _ _ q23 q17 _ (Tropic.spot_intro q6 q20 4 q17 409 rfl rfl) 100 rfl q51))) _ (Tropic.Mag.plus _ _ _ _ q155 _ q164) :);
                                                    have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q15 409 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 409 rfl rfl) q124 (Tropic.Step.cmp_link _ q25 _ _ q153 q111) _
                                                    (Tropic.Mag.plus _ _ _ _ q154 _ q165) q166 :); (Tropic.Mag.finish _ _ q167 :)
                                                  exact Classical.byContradiction q168)

set_option maxHeartbeats 4000000 in
theorem stability {t} (m : t ≤ rounds) (w : Stream) (S T : Mask) (p : HPerm World)
    {b : G.R} (hb : ∀ U, U ⊆ past t →
      d2 (fun z => X (pad (S ∪ U) z)) (fun z => X (pad (T ∪ U) (p z))) ≤ b) :
    d2 (Y t w S) (fun z => Y t w T (p z)) ≤ b + dust r := by
  have ly : Legal Y := h.legal
  have k : (t:ℝˢ) ≤ rounds := by exact_mod_cast m
  have u := h.root_le
  let cut U := U \ oppSet (past t)
  have sub U : cut U ⊆ past t := by
    intro i; simp [cut]
  have keep U (l : U ⊆ past t) : cut U = U := HFinset.ext (by simp [cut]; exact fun _ h => l h)
  have e := propagate (lf := by exact fun I => plot_fun (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El (HFinset Col) → Scale.R G) fun J r x a => plot_fun (α := fun i => NSA.Obj.El (HFinset Col)) (β := fun i x => Scale.R G)
                                  fun J_1 r x_1 a => Plot.app (α := fun i => NSA.Obj.El World → Obj.Flag V) (β := fun i x => Scale.R G) (f := fun i => d2 (Y (x (ieval r i)) w (S ∪ cut (x_1 i)))) (Plot.app (α := fun i =>
    NSA.Obj.El World → Obj.Flag V) (β := fun i x => (NSA.Obj.El World → Obj.Flag V) → Scale.R G) (f := fun i => d2) (Plot.app (α := fun i => Nonempty (NSA.Obj.El World)) (β := fun i x =>
    (NSA.Obj.El World → Obj.Flag V) → (NSA.Obj.El World → Obj.Flag V) → Scale.R G) (f := fun i => @d2 G κ C V World (testable_prod Vertex Vertex)) (Plot.app (α := fun i => Testable World) (β := fun i x => [Nonempty
    (NSA.Obj.El World)] → (NSA.Obj.El World → Obj.Flag V) → (NSA.Obj.El World → Obj.Flag V) → Scale.R G) (Plot.app (α := fun i => Obj) (β := fun i x => [Testable x] → [Nonempty
    (NSA.Obj.El x)] → (NSA.Obj.El x → Obj.Flag V) → (NSA.Obj.El x → Obj.Flag V) → Scale.R G) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => {I : Obj.{0}} → [Testable I] → [Nonempty
    (NSA.Obj.El I)] → (NSA.Obj.El I → Obj.Flag x) → (NSA.Obj.El I → Obj.Flag x) → Scale.R G) (legal_d2 J_1) (legal_auto V J_1)) (legal_auto World J_1)) (x := fun i => testable_prod Vertex Vertex) (plot_proof (p := fun i => Testable World)
    fun i => testable_prod Vertex Vertex)) (x := fun i => instNonemptyElProdObj) (plot_proof (p := fun i => Nonempty (NSA.Obj.El World)) fun i => instNonemptyElProdObj)) (x := fun i => Y (x (ieval r i)) w (S ∪ cut (x_1 i))) (Plot.app
    (α := fun i => NSA.Obj.El Mask) (β := fun i x => NSA.Obj.El World → Obj.Flag V) (f := fun i => Y (x (ieval r i)) w) (Plot.app (α := fun i => NSA.Obj.El Stream) (β := fun i x => NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V)
    (f := fun i => Y (x (ieval r i))) (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El Stream → NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V) (ly J_1) (x := fun i => x (ieval r i)) (Plot.app (α := fun i =>
    NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x› J_1) (Plot.app
    (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto w J_1)) (x := fun i => S ∪ cut (x_1 i)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                  (GermKit.U.standard Type) Transfer.Prog.empty Col) S) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => sdiff (self := @Finset.instSDiff _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) J_1) ‹Plot (α := fun i => NSA.Obj.El (HFinset Col)) (S := internalSpace Dyn) x_1›) (legal_auto (oppSet (past t)) J_1))))))) (x := fun i z => Y (x (ieval r i)) w (T ∪ cut (x_1 i)) (HEquiv.eval p z)) (plot_fun (α := fun i => NSA.Obj.El World) (β := fun i x => Obj.Flag V) fun J_2 r_1 x_2 a => Plot.app (α := fun i => NSA.Obj.El World) (β := fun i x => Obj.Flag V) (f := fun i => Y (x (ieval r (ieval r_1 i))) w (T ∪ cut (x_1 (ieval r_1 i)))) (Plot.app (α := fun i => NSA.Obj.El Mask) (β := fun i x => NSA.Obj.El World → Obj.Flag V) (f := fun i => Y (x (ieval r (ieval r_1 i))) w) (Plot.app (α := fun i => NSA.Obj.El Stream) (β := fun i x => NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V) (f := fun i => Y (x (ieval r (ieval r_1 i)))) (Plot.app (α := fun i => NSA.Obj.El (fixed ℕ)) (β := fun i x => NSA.Obj.El Stream → NSA.Obj.El Mask → NSA.Obj.El World → Obj.Flag V) (ly J_2) (x := fun i => x (ieval r (ieval r_1 i))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El (fixed ℕ)) (T := internalSpace Dyn) (f := fun x_3 => x) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℕ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℕ)) (S := internalSpace Dyn) x› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2))))) (legal_auto w J_2)) (x := fun i => T ∪ cut (x_1 (ieval r_1 i))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) T) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => sdiff (self := @Finset.instSDiff _ fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Col) J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El (HFinset Col)) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => NSA.Obj.El (HFinset Col)) ‹Plot (α := fun i => NSA.Obj.El (HFinset Col)) (S := internalSpace Dyn) x_1› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto (oppSet (past t)) J_2)))))) (x := fun i => HEquiv.eval p (x_2 i)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) p) J_2) ‹Plot (α := fun i => NSA.Obj.El World) (S := internalSpace Dyn) x_2›)))) (
                       show G.Mod t by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : (Hy ℝ) := hnatCast t
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        let q6 := Slack 700000000
                                        let q7 := Tropic.Step.zero q5
                                        have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                        let q10 := Tropic.Step.one q5
                                        have q11 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                        let q12 := Tropic.Step.cost q5 (Scale.v root)
                                        let q13 : (Hy ℝ) := hnatCast Current.base
                                        let q14 := Tropic.Step.cost q5 q13
                                        let q15 := Q 509999999
                                        let q16 := q13 ^ 50
                                        let q17 : (Tropic.Basis q5) := { base := 207, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v root) (Tropic.fork q5 3
                                                                           (fun h => q14) fun h => q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q15) fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 7 (fun h => q6) (Tropic.fork q5 8
                                          (fun h => q2) fun h => q16))) }
                                        have q18 := Tropic.spot_intro q5 q17 6 (Tropic.Step.cost q5 q15) 207 rfl rfl
                                        let q19 := Tropic.Step.two q5
                                        let q20 := Tropic.Mag.join q5 q19 q15
                                        let q21 := Tropic.Mag.join q5 q20 (Scale.v G)
                                        have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q21)
                                        have q23 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q22)
                                        have q26 := fun (q24 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q7 q15) (@And.left _ _ (@Q_large _))
                                          (Tropic.Step.of_zero q5 q15 true q24)
                                        have q27 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q17 5 q15 207 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q15) q26 (Tropic.Mag.leftMark _ _ _ _ q22)
                                        have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q10 207 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q23 _ q27)
                                        have q29 := @Iff.mp _ (¬Tropic.Cmp q5 q19 q15 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                        have q30 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 207 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 207 5))))))) 207 rfl rfl
                                        have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q15 207 rfl rfl) q29 q11 _ q28 q30
                                        have q32 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                        have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl)
                                        have q34 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q33)
                                        have q35 := Tropic.spot_intro q5 q17 2 (Scale.v root) 207 rfl rfl
                                        have q37 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q20)
                                        have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q37) _ (@Tropic.Mag.weak q5 q17 q20 q19 q15 _ (Tropic.spot_intro q5 q17 5 q15 207 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q15) q26
                                          (@Tropic.Mag.leftMark q5 q20 q19 q15 (Tropic.Mag.rootMark q5 q20)))
                                        have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q33) _ q38
                                        have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q15 207 rfl rfl) q29 q11 _ q39 q30
                                        have q41 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q33)
                                        have q44 := fun (q42 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                        have q45 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q20)
                                        have q51 := fun (q36 : Tropic.Cmp q5 q19 q12 q10) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q12 207 rfl rfl) _ _
                                          (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) q36 q44 q45 :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q12 207 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q46)
                                          (@Tropic.checked q5 q17 _ 207 rfl rfl) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 7 q6 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) (@And.right _ _
                                          (@SlackS_cmp _)) q9 q47 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 7 q6 207 rfl rfl) q32 q11 _ q48
                                          (@Tropic.checked q5 q17 _ 207 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q49) :)
                                        have q52 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_ub _ _ q51) q44
                                        have q53 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q21)
                                        have q54 := Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) u q52 q53
                                        have q55 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q17 0 q12 207 rfl rfl) _ _ q35 (Tropic.Step.cost_ub _ _ q51) q44 (Tropic.Mag.leftMark _ _ _ _ q22)
                                        have q56 := Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q54 _ q55)
                                        have q57 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q12 207 rfl rfl) _ q56 (@Tropic.checked q5 q17 _ 207 rfl rfl)
                                        have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 7 q6 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 q57
                                        have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 7 q6 207 rfl rfl) q32 q11 _ q58 (@Tropic.checked q5 q17 _ 207 rfl rfl)
                                        have q61 := Tropic.Mag.weak q5 q17 q20 q19 q12 (Tropic.Pack.spot (Nat.pow 207 0)) (Tropic.spot_intro q5 q17 0 q12 207 rfl rfl) (Scale.v root) (Tropic.Pack.spot (Nat.pow 207 2)) q35
                                          (Tropic.Step.cost_ub _ _ q51) q44 q45
                                        have q64 := fun (q62 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q62)
                                        have q73 := fun (q60 : Tropic.Cmp q5 q19 q14 q10) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q14 207 rfl rfl) _ _
                                          (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) q60 q64 q45 :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q14 207 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q65)
                                          (@Tropic.checked q5 q17 _ 207 rfl rfl) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) (@And.left _ _ root_cmp) q52 q66 :);
                                          have q68 := (Tropic.Mag.plus q5 q17 q20 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 0)))) q61 (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 207 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 2)))) q67 :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q12 207 rfl rfl) _
                                          (Tropic.Mag.plus _ _ _ _ q41 _ q68) (@Tropic.checked q5 q17 _ 207 rfl rfl) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 7 q6 207 rfl rfl) _ _
                                          (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 q69 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) _ _
                                          (Tropic.spot_intro q5 q17 7 q6 207 rfl rfl) q32 q11 _ q70 (@Tropic.checked q5 q17 _ 207 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q71) :)
                                        have q74 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_ub _ _ q73) q64
                                        have q75 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q17 4 q13 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q16 207 rfl rfl) _ (@Eq.refl (Hy ℝ) q16) q74
                                        have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q33) _ (Tropic.Mag.ofUnit _ _ q21 _ q75)
                                        have q77 := Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.plus q5 q17 q21 _ (@Tropic.Mag.weak q5 q17 q21 q19 q14 _ (Tropic.spot_intro q5 q17 3 q14 207 rfl rfl) q13 _
                                          (Tropic.spot_intro q5 q17 4 q13 207 rfl rfl) (Tropic.Step.cost_ub _ _ q73) q64 (Tropic.Mag.leftMark _ _ _ _ q22)) _ (@Tropic.Mag.weak q5 q17 q21 _ q13 _
                                          (Tropic.spot_intro q5 q17 4 q13 207 rfl rfl) q10 _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) (@And.right _ _ root_cmp) q74 q57))
                                        have q78 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q14 207 rfl rfl) _ q77 (@Tropic.checked q5 q17 _ 207 rfl rfl)
                                        have q79 := Tropic.Mag.marked q5 q17 q21 q13 (Tropic.Pack.spot (Nat.pow 207 3)) (Tropic.spot_intro q5 q17 3 q14 207 rfl rfl) q78
                                        let q81 : (Hy ℝ) := hnatCast rounds
                                        let q82 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q81 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                        have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                        have q85 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q84)
                                        have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q83 q85
                                        have q87 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q81) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q81) q86
                                        have q88 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q81)) (Tropic.Op.leSub q5 q2 q81) k
                                        have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                        have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q89 q83 q90
                                        have q92 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q87 q88) q91
                                        have q93 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                        have q94 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 1 1 q93
                                        have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                        let q96 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                        have q97 := Tropic.X.NF.powDouble _ q96 1 _ _ (@Tropic.X.NF.powFirst q5 _) q95
                                        have q98 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 2 1 q93
                                        have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                                        have q100 := Tropic.X.NF.powStep q5 q96 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
                                          (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ)
                                          (Tropic.X.NF.setup q5)))) q97 q99
                                        have q101 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 3 3 q93
                                        have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                        have q103 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 6 6 q93
                                        have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                        have q105 := Tropic.X.NF.powDouble _ q96 6 _ _ (Tropic.X.NF.powDouble _ q96 3 _ _ q100 q102) q104
                                        have q106 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 12 12 q93
                                        have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                        have q108 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 24 1 q93
                                        have q109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
                                        let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                        let q111 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                        have q112 := Tropic.X.NF.powStep q5 q96 24 q110 q111 (Tropic.X.NF.powDouble _ q96 12 _ _ q105 q107) q109
                                        have q113 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 25 25 q93
                                        have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                        let q115 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                        let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q115
                                        have q117 := Tropic.X.NF.powEnd q5 q13 q16 50 q96 q116 rfl (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.powDouble _ q96 25 _ _ q112 q114)
                                        have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q121 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q82)
                                        have q122 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q120 q121
                                        have q123 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q81 q16) (Tropic.X.NF.atom q5 q81) q117 q122
                                        have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q81 q16) rounds_cast)
                                        have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q126 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q120 q125 q90
                                        have q127 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q123 q124) q126
                                        have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q82)
                                        have q129 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q120 q128
                                        have q131 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q84)
                                        have q132 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q125 q131
                                        have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q142 := fun (q1 : ¬Scale.Mod G q2) => have q136 := (fun (q80 : ¬Tropic.Cmp q5 q19 q2 q16) => have q118 := (Tropic.X.D.small q5 true q2 true q16 q116 q117 q80 :);
                                          have q130 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q118 q119) q127 q129 :); have q134 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q92 q130 q132)
                                          (Tropic.X.NF.atom q5 q2) q133 :); have q135 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg t) q134 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1 q135 :) :);
                                          have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 8 q2 207 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q16 207 rfl rfl) (Classical.byContradiction q136) (Tropic.Step.cmp_z q5
                                          (Scale.v G) q2 q10 q1) (Tropic.Mag.leftMark _ _ _ _ q22) :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q17 q21 _ (@Tropic.Mag.weak q5 q17 q21 q19 q13 _
                                          (Tropic.spot_intro q5 q17 4 q13 207 rfl rfl) q14 _ (Tropic.spot_intro q5 q17 3 q14 207 rfl rfl) (@Tropic.Step.cost_lb q5 q13) q74 (Tropic.Mag.leftMark _ _ _ _ q22)) 50) _ q137 :);
                                          have q139 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q79 50) _ q138 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q10 207 rfl rfl) _ _
                                          (Tropic.spot_intro q5 q17 8 q2 207 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q76 _ q139) (@Tropic.checked q5 q17 _ 207 rfl rfl) :); have q141 := (Tropic.Mag.joinOut _ _ _ _
                                          (Tropic.Mag.joinOut _ _ _ _ q31 q59) q140 :); (Tropic.Mag.finish _ _ q141 :)
                                        exact Classical.byContradiction q142))
    (f := fun s U => d2 (Y s w (S ∪ cut U)) (fun z => Y s w (T ∪ cut U) (p z)))
    (a := b) (r := 4*fee r) ?_ ?_ t le_rfl ∅
  · have emp A : A ∪ cut ∅ = (A : Mask) := by unfold cut; (suffices q0 : ∀ (capture : ℕ), ∀ (x27 : Finset (Fin capture)), ∀ (x28 : Finset (Fin capture)), ∀ (x29 : Finite (Fin capture)), @Eq (Finset (Fin capture)) (@Union.union (Finset
                                                             (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable (a = b))) x27 (@sdiff (Finset (Fin capture)) (@Finset.instSDiff (Fin capture) (fun a b =>
                                                             Classical.propDecidable (a = b))) ∅ (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin capture⟩, x28⟩, x29⟩)))) x27 from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              let q11 := HFinset Col
                                                              let q23 : (NSA.Obj.El q11) := ∅
                                                              have q24 := instHFiniteHFin cols
                                                              have q25 := @HFinset.instUnionEl._proof_1 Col A (q23 \ oppSet (past t))
                                                              have q28 := @HFinset.instSDiffEl._proof_1 Col q23 (oppSet (past t))
                                                              have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                                (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                Finset ρ.2) _ _ q6 :); have q43 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage A q9) =>
                                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage)
                                                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :);
                                                                have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q42 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run
                                                                (q14.run i))))) (q16 : Rep q14.stage (past t) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run (q14.run i)))
                                                                (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :);
                                                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q14.run i))))
                                                                (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q19 :); have q40 := (fun (q21 : Reidx q14.stage)
                                                                (q22 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q8.run (q14.run (q21.run i)))))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q14) q21))) :);
                                                                have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q11 _ A _ (fun i => q9 (q14.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q10 q14) q21) :);
                                                                have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Col) _ q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q11 _ q23 _
                                                                (fun i => ∅) q26 q29 :); have q31 := (@Transfer.Prog.models_assumeProof q21.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
                                                                ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) (past t)) q24 (fun i =>
                                                                ⟨⟨PUnit.unit, Fin (q2 (q8.run (q14.run (q21.run i))))⟩, q15 (q21.run i)⟩) q22 (@Transfer.Prog.models_push _ _ _ q11 _ _ _ _ q26 (@Rep.reidx _ _ _ _ q15 q16 q21)) :);
                                                                have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ q24 (past t)) _ q31 :); have q33 := (@Transfer.Prog.models_push q21.stage
                                                                ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q11
                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) q23) (oppSet (past t)) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q8.run (q14.run
                                                                (q21.run i))))⟩, ∅⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Fin (q2 (q8.run (q14.run (q21.run i))))⟩, q15 (q21.run i)⟩, q22 i⟩)) q30 q32 :);
                                                                have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q11 _ (q23 \ oppSet (past t)) _ (fun (i : ShelfModel.Sample) => @sdiff (Finset (Fin (q2 (q8.run (q14.run
                                                                (q21.run i)))))) (@Finset.instSDiff (Fin (q2 (q8.run (q14.run (q21.run i))))) (fun a b => Classical.propDecidable (a = b))) ∅ (Set.Finite.toFinset (oppSet._proof_1
                                                                ⟨⟨⟨PUnit.unit, Fin (q2 (q8.run (q14.run (q21.run i))))⟩, q15 (q21.run i)⟩, q22 i⟩))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q33) :);
                                                                have q35 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q34) (Rep.reidx (Rep.reidx q10 q14) q21) :); have q38 := (fun (q36 : ShelfModel.Sample) => q0 _
                                                                (q9 (q14.run (q21.run q36))) (q15 (q21.run q36)) (q22 q36) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.dischargeProof _ _ _ (id
                                                                (instHFiniteHFin cols)) _ (Transfer.tr_fact (IsHFinite Col) _ q20) q40 :) :); (Transfer.discharge _ _ Mask _ _ q13 q42 :) :); (Transfer.discharge _ _ q11 _ _ q7 q43 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :)
                                                              exact Transfer.doneClose _ _ q46); clear A; intro capture A capture capture); simp
    rw [emp,emp] at e
    apply e.trans
    gcongr
    unfold dust fee; (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast t
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                      let q4 : (Hy ℝ) := hnatCast cols
                      let q5 := Scale.res G q4
                      let q6 := r / q5 ^ 10
                      let q7 := 4 * q6
                      let q8 := Scale.res G q2 * q7
                      let q9 := r / q5 ^ 8
                      have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                      let q13 := Slack 700000000
                      let q14 := Tropic.Step.zero q12
                      have q16 := fun (q10 : Tropic.Good q12 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q12 true true q13) (Tropic.Op.ltNot q12 q14 q13) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q12 q13 true q10)
                      let q17 := Tropic.Step.one q12
                      have q18 := Tropic.Step.cmp_link q12 (Scale.v root) q13 q17 (@And.right _ _ (@SlackS_cmp _)) q16
                      let q19 := Tropic.Step.cost q12 (Scale.v root)
                      let q20 := Q 509999999
                      let q21 := Scale.R.val q5
                      let q22 := q4 - q21
                      let q23 : (Hy ℝ) := hnatCast Current.base
                      let q24 := Tropic.Step.cost q12 q23
                      let q25 := q23 ^ 100
                      let q26 := q21 ^ 10
                      let q27 := Tropic.Op.inv q12 q26
                      let q28 := Scale.R.val r / Scale.R.val (q5 ^ 10)
                      let q29 := Scale.R.val (Scale.res G q2)
                      let q30 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4) (Scale.R.val q6)
                      let q31 := q29 * Scale.R.val q7
                      let q32 := q21 ^ 8
                      let q33 := Tropic.Op.inv q12 q32
                      let q34 := Scale.R.val r / Scale.R.val (q5 ^ 8)
                      let q35 := q23 ^ 50
                      let q36 := q2 - q29
                      let q37 : (Tropic.Basis q12) := { base := 849, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q19) (Tropic.fork q12 1 (fun h => q17) fun h => Scale.v root))
                                                          (Tropic.fork q12 3 (fun h => q20) (Tropic.fork q12 4 (fun h => Tropic.Step.cost q12 q20) fun h => q13))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q22) (Tropic.fork q12 7
                                                          (fun h => q24) fun h => q23)) (Tropic.fork q12 9 (fun h => q25) (Tropic.fork q12 10 (fun h => q4) fun h => q21)))) (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12
                        (fun h => q26) (Tropic.fork q12 13 (fun h => q27) fun h => Scale.R.val r)) (Tropic.fork q12 15 (fun h => q28) (Tropic.fork q12 16 (fun h => q29) fun h => q30))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => q31)
                        (Tropic.fork q12 19 (fun h => q32) fun h => q33)) (Tropic.fork q12 22 (Tropic.fork q12 21 (fun h => q34) fun h => q35) (Tropic.fork q12 23 (fun h => q2) fun h => q36)))) }
                      have q38 := Tropic.spot_intro q12 q37 4 (Tropic.Step.cost q12 q20) 849 rfl rfl
                      let q39 := Tropic.Step.two q12
                      let q40 := Tropic.Mag.join q12 q39 q20
                      let q41 := Tropic.Mag.join q12 q40 (Scale.v G)
                      have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q41)
                      have q43 := Tropic.Mag.marked _ _ _ _ _ q38 (Tropic.Mag.rightMark _ _ _ _ q42)
                      have q46 := fun (q44 : Tropic.Good q12 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q12 true true q20) (Tropic.Op.ltNot q12 q14 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q20 true q44)
                      have q47 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q37 3 q20 849 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q12 q20) q46 (Tropic.Mag.leftMark _ _ _ _ q42)
                      have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q17 849 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47)
                      have q49 := @Iff.mp _ (¬Tropic.Cmp q12 q39 q20 q17) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                      have q50 := Tropic.checked q12 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 849 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 849 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 849 1))
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 849 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 849 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 849 3))))))) 849 rfl rfl
                      have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 3 q20 849 rfl rfl) q49 q18 _ q48 q50
                      have q52 := @Iff.mp _ (¬Tropic.Cmp q12 q20 q13 q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                      have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl)
                      have q54 := Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q53)
                      have q55 := Tropic.spot_intro q12 q37 2 (Scale.v root) 849 rfl rfl
                      have q57 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q40)
                      have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q38 q57) _ (@Tropic.Mag.weak q12 q37 q40 q39 q20 _ (Tropic.spot_intro q12 q37 3 q20 849 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q12 q20) q46
                        (@Tropic.Mag.leftMark q12 q40 q39 q20 (Tropic.Mag.rootMark q12 q40)))
                      have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q53) _ q58
                      have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 3 q20 849 rfl rfl) q49 q18 _ q59 q50
                      have q61 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q53)
                      have q64 := fun (q62 : Tropic.Good q12 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q62)
                      have q65 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q40)
                      have q71 := fun (q56 : Tropic.Cmp q12 q39 q19 q17) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) q56 q64 q65 :);
                        have q67 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 849 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q61 _ q66) (@Tropic.checked q12 q37 _ 849 rfl rfl) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q16 q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) q52 q18 _ q68 (@Tropic.checked q12 q37 _ 849 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q69) :)
                      have q72 := Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q71) q64
                      have q73 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q41)
                      have q74 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) u q72 q73
                      have q75 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q37 0 q19 849 rfl rfl) _ _ q55 (Tropic.Step.cost_ub _ _ q71) q64 (Tropic.Mag.leftMark _ _ _ _ q42)
                      have q76 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q74 _ q75)
                      have q77 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 849 rfl rfl) _ q76 (@Tropic.checked q12 q37 _ 849 rfl rfl)
                      have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q16 q77
                      have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) q52 q18 _ q78 (@Tropic.checked q12 q37 _ 849 rfl rfl)
                      have q81 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      have q82 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 1 1 q81
                      have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                      let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))
                      have q85 := Tropic.X.NF.powDouble _ q84 1 _ _ (@Tropic.X.NF.powFirst q12 _) q83
                      have q86 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 2 1 q81
                      have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                      have q88 := Tropic.X.NF.powStep q12 q84 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))))
                        (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))) q85 q87
                      have q89 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 3 3 q81
                      have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
                      have q91 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 6 6 q81
                      have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                      have q93 := Tropic.X.NF.powDouble _ q84 6 _ _ (Tropic.X.NF.powDouble _ q84 3 _ _ q88 q90) q92
                      have q94 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 12 12 q81
                      have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                      have q96 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 24 1 q81
                      have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                      let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))
                      let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))
                      have q100 := Tropic.X.NF.powStep q12 q84 24 q98 q99 (Tropic.X.NF.powDouble _ q84 12 _ _ q93 q95) q97
                      have q101 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 25 25 q81
                      have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                      have q103 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q23 _ _ _ 50 50 q81
                      have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                      have q105 := Tropic.X.NF.powDouble _ q84 50 _ _ (Tropic.X.NF.powDouble _ q84 25 _ _ q100 q102) q104
                      let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q106
                      have q108 := Tropic.X.NF.powEnd q12 q23 q25 100 q84 q107 rfl (Tropic.X.NF.atom q12 q23) q105
                      have q111 := Tropic.Mag.weak q12 q37 q40 q39 q19 (Tropic.Pack.spot (Nat.pow 849 0)) (Tropic.spot_intro q12 q37 0 q19 849 rfl rfl) (Scale.v root) (Tropic.Pack.spot (Nat.pow 849 2)) q55
                        (Tropic.Step.cost_ub _ _ q71) q64 q65
                      have q114 := fun (q112 : Tropic.Good q12 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q112)
                      have q123 := fun (q110 : Tropic.Cmp q12 q39 q24 q17) => have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) q110 q114 q65 :);
                        have q116 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q61 _ q115) (@Tropic.checked q12 q37 _ 849 rfl rfl) :);
                        have q117 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) (@And.left _ _ root_cmp) q72 q116 :); have q118 := (Tropic.Mag.plus q12 q37 q40 (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 849 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 849 0)))) q111 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 849 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 849 2)))) q117 :);
                        have q119 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 0 q19 849 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q61 _ q118) (@Tropic.checked q12 q37 _ 849 rfl rfl) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _
                        (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q16 q119 :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) q52 q18 _ q120 (@Tropic.checked q12 q37 _ 849 rfl rfl) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q121) :)
                      have q124 := Tropic.Mag.weak q12 q37 q41 q39 q24 (Tropic.Pack.spot (Nat.pow 849 7)) (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 849 8)) (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl)
                        (Tropic.Step.cost_ub _ _ q123) q114 (Tropic.Mag.leftMark _ _ _ _ q42)
                      have q125 := Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q123) q114
                      have q126 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) (@And.right _ _ root_cmp) q125 q77
                      have q127 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q124 _ q126)
                      have q128 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) _ q127 (@Tropic.checked q12 q37 _ 849 rfl rfl)
                      have q129 := Tropic.Mag.marked q12 q37 q41 q23 (Tropic.Pack.spot (Nat.pow 849 7)) (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) q128
                      have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q53) _ (Tropic.Mag.times _ _ _ _ q129 100)
                      have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q140 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      let q141 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q140
                      have q142 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q141
                      have q143 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q139 q142
                      have q144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q4 q25) (Tropic.X.NF.atom q12 q4) q108 q143
                      have q145 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q4 q25) cols_cast)
                      have q146 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q147 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12))
                      have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q139 q146 q147
                      have q149 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q144 q145) q148
                      have q150 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q140)
                      have q151 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q139 q150
                      have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q156 := fun (q80 : ¬Tropic.Cmp q12 (Scale.v G) q4 q17) => have q136 := (fun (q109 : Tropic.Cmp q12 q39 q4 q25) => have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 10 q4 849 rfl rfl) _ _
                        (Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) q109 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.leftMark _ _ _ _ q42) :); have q132 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 q41 _
                        (@Tropic.Mag.ofPow q12 q37 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q25 _ (@Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) 100 rfl q125)) _ q131 :); have q133 := (Tropic.Mag.plus _ _ _ _
                        (@Tropic.Mag.times q12 q37 q41 _ (@Tropic.Mag.weak q12 q37 q41 q39 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q24 _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) (@Tropic.Step.cost_lb q12 q23) q125
                        (Tropic.Mag.leftMark _ _ _ _ q42)) 100) _ q132 :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 10 q4 849 rfl rfl) q80 q18 _
                        (Tropic.Mag.plus _ _ _ _ q130 _ q133) (@Tropic.checked q12 q37 _ 849 rfl rfl) :); have q135 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q79) q134 :); (Tropic.Mag.finish _ _ q135 :) :);
                        have q137 := (Tropic.X.D.small q12 true q4 true q25 q107 q108 q136 :); have q152 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q137 q138) q149 q151 :); have q154 := (Tropic.X.D.doneNeg _ _ _ _ _ q152
                        (Tropic.X.NF.atom q12 q4) q153 :); have q155 := (Tropic.Step.sign_zero q12 q4 (Cash.NSARules.nat_nonneg cols) q154 :); (Tropic.Step.cmp_z _ _ _ _ q80 q155 :)
                      have q157 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q156)
                      have q158 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q17 q22) (@Iff.refl _) q157
                      let q162 : (Hy ℝ) := hnatCast rounds
                      let q163 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q162 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q165 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      let q166 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q165
                      have q167 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q166
                      have q168 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q164 q167
                      have q169 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q2 q162) (Tropic.X.NF.atom q12 q2) (Tropic.X.NF.atom q12 q162) q168
                      have q170 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q2 q162)) (Tropic.Op.leSub q12 q2 q162) k
                      have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q172 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q171 q164 q147
                      have q173 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q169 q170) q172
                      have q175 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q53) _ (@Tropic.Mag.ofUnit q12 q37 q41 _ (@Tropic.Mag.ofPow q12 q37 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q35 _
                        (@Tropic.spot_intro q12 q37 22 q35 849 rfl rfl) 50 rfl q125))
                      let q182 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q23 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      let q183 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q182
                      have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q186 := Tropic.X.NF.powEnd q12 q23 q35 50 q84 q183 rfl (Tropic.X.NF.atom q12 q23) (Tropic.X.NF.powDouble _ q84 25 _ _ q100 q102)
                      have q187 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q188 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q163)
                      have q189 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q187 q188
                      have q190 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q162 q35) (Tropic.X.NF.atom q12 q162) q186 q189
                      have q191 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q162 q35) rounds_cast)
                      have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q187 q192 q147
                      have q194 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q190 q191) q193
                      have q195 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q163)
                      have q196 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q187 q195
                      let q198 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q165
                      have q199 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q198
                      have q200 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q192 q199
                      have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q204 := fun (q161 : ¬Tropic.Cmp q12 (Scale.v G) q2 q17) => have q181 := (fun (q174 : Tropic.Cmp q12 q39 q2 q35) => have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 23 q2 849 rfl rfl) _ _
                        (Tropic.spot_intro q12 q37 22 q35 849 rfl rfl) q174 (Tropic.Step.cmp_z _ _ _ _ q161) (Tropic.Mag.leftMark _ _ _ _ q42) :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q37 q41 _
                        (@Tropic.Mag.weak q12 q37 q41 q39 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q24 _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) (@Tropic.Step.cost_lb q12 q23) q125
                        (Tropic.Mag.leftMark _ _ _ _ q42)) 50) _ q176 :); have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q129 50) _ q177 :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 23 q2 849 rfl rfl) q161 q18 _ (Tropic.Mag.plus _ _ _ _ q175 _ q178) (@Tropic.checked q12 q37 _ 849 rfl rfl) :);
                        have q180 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q79) q179 :); (Tropic.Mag.finish _ _ q180 :) :); have q184 := (Tropic.X.D.small q12 true q2 true q35 q183
                        (@Tropic.X.NF.powEnd q12 q23 q35 50 q84 _ rfl (Tropic.X.NF.atom q12 q23) (Tropic.X.NF.powDouble _ q84 25 _ _ q100 q102)) q181 :); have q197 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.negate _ _ _ _ _ q184 q185) q194 q196 :); have q202 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q173 q197 q200) (Tropic.X.NF.atom q12 q2) q201 :);
                        have q203 := (Tropic.Step.sign_zero q12 q2 (Cash.NSARules.nat_nonneg t) q202 :); (Tropic.Step.cmp_z _ _ _ _ q161 q203 :)
                      have q205 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q204)
                      have q206 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q17 q36) (@Iff.refl _) q205
                      let q209 := Tropic.Op.sub q12 q31 q34
                      have q210 := Tropic.Op.scaleMul q12 4 q28 q30 1 4 rfl (Tropic.Op.castRow q12 4)
                      let q211 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      have q212 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q211
                      have q213 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) (Scale.R.val r) _ _ _ 1 q212
                      have q214 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 (@Eq.refl Bool true)
                      have q215 := Tropic.X.NF.mul _ (Scale.R.val r) _ q28 _ _ _ (Tropic.Op.divRow q12 (Scale.R.val r) q26) (Tropic.X.NF.atom q12 (Scale.R.val r)) (Tropic.X.NF.atom q12 q27) q214
                      let q216 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) (Scale.R.val r) (nat_lit 1) q211
                      have q217 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q216
                      have q218 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q217 (@Eq.refl Bool true)
                      let q219 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q216
                      let q220 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨4, 0, 0⟩) q216
                      have q221 := Tropic.X.NF.scale q12 q28 q30 q219 q220 0 4 3 0 (@Eq.refl Bool true) q210 q215 q218
                      have q222 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q29 _ _ _ 1 q217
                      have q223 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q222 rfl
                      let q224 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      let q225 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q29 (nat_lit 1) q216
                      let q226 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨4, 0, 0⟩) q225
                      have q227 := Tropic.X.NF.mul q12 q29 q30 q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q224) q220 q226 (@Eq.refl (Hy ℝ) q31) (Tropic.X.NF.atom q12 q29) q221 q223
                      have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q225 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      let q229 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 4, 0⟩) q225
                      let q231 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      have q232 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q231
                      have q233 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) (Scale.R.val r) _ _ _ 1 q232
                      have q234 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 (@Eq.refl Bool true)
                      have q235 := Tropic.X.NF.mul _ (Scale.R.val r) _ q34 _ _ _ (Tropic.Op.divRow q12 (Scale.R.val r) q32) (Tropic.X.NF.atom q12 (Scale.R.val r)) (Tropic.X.NF.atom q12 q33) q234
                      have q238 := fun (q236 : ¬Tropic.Good q12 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q12 true true (Scale.R.val r))
                        (Tropic.Op.ltNot q12 q14 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos (charge h))) (Tropic.Step.sign_cover _ _ q236)
                      have q239 := Tropic.Step.prod_sign q12 (Scale.R.val r) q33 q34 (Tropic.Op.divRow q12 (Scale.R.val r) q32) false false (Classical.byContradiction q238) (@Iff.mpr _ _ (@Tropic.Step.inv_good q12 q32 q33 rfl _ _)
                        (@Tropic.Step.pow_even q12 q21 q32 4 rfl))
                      let q240 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) (Scale.R.val r) (nat_lit 1) q231
                      let q241 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q240
                      have q242 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q229 q241
                      have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q240 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q245 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q226
                      let q246 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q240
                      have q247 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q12) q226 q246 q241 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q226 q244 q245
                      have q248 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q31 q34) q227 q235 q247
                      have q249 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q225 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q250 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q240 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q251 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q12) q229 q241 q226 q246 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q12)) q249 q250 q147
                      let q252 := Scale.R.val q8
                      let q253 := Scale.R.val q9
                      have q262 := Tropic.Step.prod_sign q12 (Scale.R.val r) q27 q28 (Tropic.Op.divRow q12 (Scale.R.val r) q26) false false (Classical.byContradiction q238) (@Iff.mpr _ _ (@Tropic.Step.inv_good q12 q26 q27 rfl _ _)
                        (@Tropic.Step.pow_even q12 q21 q26 5 rfl))
                      have q263 := Tropic.X.D.good q12 true q30 false q28 q219 q215 q262
                      have q264 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q263 q218) q221
                      have q269 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q217 rfl
                      have q270 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q216 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q284 := Tropic.spot_intro q12 q37 14 (Scale.R.val r) 849 rfl rfl
                      have q288 := fun (q285 : Tropic.Good q12 false false (Scale.R.val r)) => have q286 := (Tropic.Step.of_zero q12 (Scale.R.val r) true q285 :);
                        (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q12 true true (Scale.R.val r)) (Tropic.Op.ltNot q12 q14 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) (Charge.pos
                           (charge h))) q286 :)
                      have q324 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 q40 _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q25 _
                        (Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) 100 rfl q125))) 2
                      have q347 := fun (q345 : Tropic.Good q12 false false q25) => Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q123) q114 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q12 q23 q25 99 rfl) q345)
                      have q355 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q246
                      have q356 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q12) q226 q246 q229 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q246 q249 q355
                      have q374 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q375 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q374 q167
                      have q376 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q2 q29) (Tropic.X.NF.atom q12 q2) (Tropic.X.NF.atom q12 q29) q375
                      let q377 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q224
                      let q378 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q166 q377
                      have q379 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q377
                      have q380 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q12) q166 q377 q198 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q377 q201 q379
                      have q390 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 q41 _ (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q25 _
                        (Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) 100 rfl q125))) 2
                      have q391 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q37 q41 _ q124 200) _ q390
                      let q398 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
                      let q399 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q398
                      have q401 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q398 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q402 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q398
                      have q404 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q398 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q405 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q141
                      have q406 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q12) q141 q402 q399 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q141 q404 q405
                      have q407 := Tropic.X.NF.sub q12 q4 q21 q22 q141 q399 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q141 q402) (Tropic.Op.subRow q12 q4 q21) (Tropic.X.NF.atom q12 q4) (Tropic.X.NF.atom q12 q21) q406
                      have q409 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q146 q404 q147
                      have q410 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q4 q25) cols_cast)
                      let q411 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q106
                      have q412 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q411
                      have q413 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q153 q412
                      have q414 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q411 q399
                      have q415 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q413 q414
                      have q417 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q404 q412
                      have q424 := Tropic.Mag.scaleLB _ _ q41 _ _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl)
                      have q425 := Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.times _ _ _ _ q424 100)
                      have q431 := fun (q1 : ¬q8 ≤ q9) => have q255 := (fun (q208 : ¬Tropic.Promo q12 true q209 q31) => have q230 := (Tropic.X.D.negate q12 true q209 q226 q229 (Tropic.X.D.lack q12 q209 true q31 q226 q227 q208) q228 :);
                        have q243 := (Tropic.X.D.plus q12 true q209 q229 q241 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q229 q241) q230 (Tropic.X.D.good _ _ q209 false _ q241 q235 q239) q242 :); have q254 := (@Iff.mpr (q252 ≤ q253)
                        (Tropic.Good q12 true true q209) (Tropic.Op.leSub q12 q31 q34) (Tropic.X.D.doneNeg _ _ _ _ _ q243 q248 q251) :); (q1 (Iff.mpr (@RTrop.le G q8 q9) q254) :) :); have q258 := (Tropic.Step.promo_cmp _ _ _ _
                        (Classical.byContradiction q255) :); have q261 := (fun (q259 : Tropic.Good q12 false false q209) => have q260 := (@Iff.mpr (q252 ≤ q253) (Tropic.Good q12 true true q209) (Tropic.Op.leSub q12 q31 q34)
                        (Tropic.Step.of_zero _ _ true q259) :); (q1 (Iff.mpr (@RTrop.le G q8 q9) q260) :) :); have q273 := (fun (q257 : Tropic.Good q12 false false q21) => have q265 := (Tropic.Step.of_zero q12 q26 true (@Iff.mpr _ _
                        (@Tropic.Step.pow_zero_link q12 q21 q26 9 rfl) q257) :); have q266 := (Iff.mpr (Tropic.Step.inv_good q12 q26 q27 rfl true true) q265 :); have q267 := (Tropic.Step.prod_sign q12 (Scale.R.val r) q27 q28
                        (Tropic.Op.divRow q12 (Scale.R.val r) q26) false true (Classical.byContradiction q238) q266 :); have q268 := (Tropic.X.D.good q12 true q30 true q28 q219 q215 q267 :); have q271 := (Tropic.X.D.doneNeg _ _ _ _ _
                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q268 q269) q221 q270 :); have q272 := (Tropic.Step.prod_right q12 q29 q30 q31 rfl (Tropic.Step.sign_zero _ _ q264 q271) :); (Tropic.Step.cmp_link _ q39 _ _ q258 q261 q272 :) :);
                        have q274 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q12 q37 11 q21 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 12 q26 849 rfl rfl) _ (@Eq.refl (Hy ℝ) q26) q273 :); have q275 := (Tropic.Mag.ofUnit _ _ q40 _
                        (Tropic.Mag.negUnit _ _ _ q274) :); have q281 := (fun (q276 : Tropic.Good q12 false false q26) => have q277 := (Tropic.Step.prod_sign q12 (Scale.R.val r) q27 q28 (Tropic.Op.divRow q12 (Scale.R.val r) q26) false true
                        (Classical.byContradiction q238) (@Iff.mpr _ _ (Tropic.Step.inv_good q12 q26 q27 rfl true true) (@Tropic.Step.of_zero q12 q26 _ q276)) :); have q278 := (Tropic.X.D.good q12 true q30 true q28 q219 q215 q277 :);
                        have q279 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q278 q269) q221 q270 :); have q280 := (Tropic.Step.prod_right q12 q29 q30 q31 rfl (Tropic.Step.sign_zero _ _ q264 q279) :);
                        (Tropic.Step.cmp_link _ q39 _ _ q258 q261 q280 :) :); have q282 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q37 12 q26 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 13 q27 849 rfl rfl) rfl q281 :);
                        have q283 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q282) :); have q296 := (fun (q289 : Tropic.Good q12 false false q27) => have q290 := (Tropic.Step.of_zero q12 q26 true (@Iff.mp _ _
                        (@Tropic.Step.inv_good q12 q26 q27 rfl _ _) q289) :); have q291 := (Iff.mpr (Tropic.Step.inv_good q12 q26 q27 rfl true true) q290 :); have q292 := (Tropic.Step.prod_sign q12 (Scale.R.val r) q27 q28
                        (Tropic.Op.divRow q12 (Scale.R.val r) q26) false true (Classical.byContradiction q238) q291 :); have q293 := (Tropic.X.D.good q12 true q30 true q28 q219 q215 q292 :); have q294 := (Tropic.X.D.doneNeg _ _ _ _ _
                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q293 q269) q221 q270 :); have q295 := (Tropic.Step.prod_right q12 q29 q30 q31 rfl (Tropic.Step.sign_zero _ _ q264 q294) :); (Tropic.Step.cmp_link _ q39 _ _ q258 q261 q295 :) :);
                        have q297 := (Tropic.Step.prod_nz q12 (Scale.R.val r) q27 q28 (Tropic.Op.divRow q12 (Scale.R.val r) q26) q288 q296 :); have q298 := (Tropic.Mag.ofMul q12 q37 (Scale.R.val r) (Tropic.Pack.spot
                        (Nat.pow 849 14)) q284 q27 (Tropic.Pack.spot (Nat.pow 849 13)) (Tropic.spot_intro q12 q37 13 q27 849 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 849 15)) (Tropic.spot_intro q12 q37 15 q28 849 rfl rfl)
                        (Tropic.Op.divRow q12 (Scale.R.val r) q26) q297 :); have q299 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q298) _ (@Tropic.Mag.ofUnit q12 q37 q40 _ (@Tropic.Mag.ofMul q12 q37 q29 _
                        (@Tropic.spot_intro q12 q37 16 q29 849 rfl rfl) q30 _ (@Tropic.spot_intro q12 q37 17 q30 849 rfl rfl) q31 _ (@Tropic.spot_intro q12 q37 18 q31 849 (@Eq.refl (Hy ℝ) q31) rfl) (@Eq.refl (Hy ℝ) q31)
                        (@Tropic.Step.cmp_link q12 q39 q209 q31 q258 q261))) :); have q300 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q275 _ q283) _ q299 :); have q308 := (fun (q301 : Tropic.Good q12 false false q32) =>
                        have q302 := (Tropic.Step.of_zero q12 q26 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q12 q21 q26 9 (@Eq.refl (Hy ℝ) q26)) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q21 q32 7 rfl) q301)) :);
                        have q303 := (Iff.mpr (Tropic.Step.inv_good q12 q26 q27 rfl true true) q302 :); have q304 := (Tropic.Step.prod_sign q12 (Scale.R.val r) q27 q28 (Tropic.Op.divRow q12 (Scale.R.val r) q26) false true
                        (Classical.byContradiction q238) q303 :); have q305 := (Tropic.X.D.good q12 true q30 true q28 q219 q215 q304 :); have q306 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q305 q269) q221 q270 :);
                        have q307 := (Tropic.Step.prod_right q12 q29 q30 q31 rfl (Tropic.Step.sign_zero _ _ q264 q306) :); (Tropic.Step.cmp_link _ q39 _ _ q258 q261 q307 :) :); have q309 := (Tropic.Mag.ofInv _ _ _ _
                        (Tropic.spot_intro q12 q37 19 q32 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 20 q33 849 rfl rfl) (@Eq.refl (Hy ℝ) q33) q308 :); have q310 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 q40 _
                        (@Tropic.Mag.ofPow q12 q37 q21 _ (Tropic.spot_intro q12 q37 11 q21 849 rfl rfl) q32 _ (@Tropic.spot_intro q12 q37 19 q32 849 rfl rfl) 8 rfl q273)) _ (Tropic.Mag.ofUnit _ _ q40 _ q309) :); have q318 := (fun
                        (q311 : Tropic.Good q12 false false q33) => have q312 := (@Iff.mpr (Tropic.Good q12 false false q26) (Tropic.Good q12 false false q21) (Tropic.Step.pow_zero_link q12 q21 q26 9 rfl) (@Iff.mp _ _
                        (@Tropic.Step.pow_zero_link q12 q21 q32 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q32 q33 (@Eq.refl (Hy ℝ) q33) _ _) q311)) :); have q313 := (Iff.mpr (Tropic.Step.inv_good q12 q26 q27 rfl true true)
                        (Tropic.Step.of_zero q12 q26 true q312) :); have q314 := (Tropic.Step.prod_sign q12 (Scale.R.val r) q27 q28 (Tropic.Op.divRow q12 (Scale.R.val r) q26) false true (Classical.byContradiction q238) q313 :);
                        have q315 := (Tropic.X.D.good q12 true q30 true q28 q219 q215 q314 :); have q316 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q315 q269) q221 q270 :);
                        have q317 := (Tropic.Step.prod_right q12 q29 q30 q31 rfl (Tropic.Step.sign_zero _ _ q264 q316) :); (Tropic.Step.cmp_link _ q39 _ _ q258 q261 q317 :) :); have q319 := (Tropic.Step.prod_nz q12 (Scale.R.val r) q33 q34
                        (Tropic.Op.divRow q12 (Scale.R.val r) q32) q288 q318 :); have q320 := (Tropic.Mag.ofMul _ _ _ _ q284 _ _ (Tropic.spot_intro q12 q37 20 q33 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 21 q34 849 rfl rfl)
                        (Tropic.Op.divRow q12 (Scale.R.val r) q32) q319 :); have q321 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q320) :); have q322 := (Tropic.Mag.plus _ _ _ _ q321 _ (@Tropic.Mag.ofUnit q12 q37 q40 _
                        (@Tropic.Mag.ofPow q12 q37 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q35 _ (Tropic.spot_intro q12 q37 22 q35 849 rfl rfl) 50 rfl q125)) :); have q323 := (Tropic.Mag.plus _ _ _ _ q300 _
                        (Tropic.Mag.plus _ _ _ _ q310 _ q322) :); have q329 := (fun (q325 : ¬Tropic.Cmp q12 q39 q30 q28) => have q326 := (Tropic.X.D.small q12 false q30 false q28 q219 q215 q325 :); have q327 := (Tropic.X.D.donePos _ _ _ _
                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q326 q218) q221 :); (Tropic.Step.cmp_link _ q39 _ _ q258 q261 (Tropic.Step.prod_right q12 q29 q30 q31 rfl q327) :) :); have q332 := (fun (q330 : Tropic.Good q12 false false q30) =>
                        Tropic.Step.cmp_link _ q39 _ _ q258 q261 (Tropic.Step.prod_right q12 q29 q30 q31 rfl q330) :); have q333 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 17 q30 849 rfl rfl) _ _
                        (Tropic.spot_intro q12 q37 15 q28 849 rfl rfl) (Classical.byContradiction q329) q332 q65 :); have q334 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q40 _ (@Tropic.Mag.times q12 q37 q40 _
                        (@Tropic.Mag.scaleLB q12 q37 q40 q23 _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl)) 149) _ (@Tropic.Mag.times q12 q37 q40 _ (@Tropic.Mag.weak q12 q37 q40 q39 q24 _
                        (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) (Tropic.Step.cost_ub _ _ q123) q114 q65) 150)) _ (Tropic.Mag.plus _ _ _ _ q324 _ q333) :); have q338 := (fun
                        (q336 : Tropic.Good q12 false false q29) => Tropic.Step.cmp_link _ q39 _ _ q258 q261 (Tropic.Step.prod_left q12 q29 q30 q31 rfl q336) :); have q353 := (fun (q351 : ¬Tropic.Good q12 true false q209) => q1
                        (@Iff.mpr _ _ (@RTrop.le G q8 q9) (@Iff.mpr _ _ (Tropic.Op.leSub q12 q31 q34) (@Tropic.Step.sign_cover q12 q209 q351))) :); have q354 := (Tropic.X.D.good _ _ q34 _ _ _ q248 (Classical.byContradiction q353) :);
                        have q360 := (fun (q349 : ¬Tropic.Cmp q12 q39 q34 q31) => have q350 := (Tropic.X.D.small q12 true q34 true q31 q226 q227 q349 :); have q357 := (Tropic.X.D.plus q12 true q34 q229 (@Cash.Proof.node (Hy ℝ)
                        (Tropic.X.NF.setup q12) q226 q246) q246 (Tropic.X.D.negate _ _ _ _ _ q350 q228) q354 q356 :); have q358 := (Tropic.Step.sign_zero _ _ q239 (Tropic.X.D.doneNeg _ _ _ _ _ q357 q235 q244) :); (Tropic.Step.prod_nz q12
                        (Scale.R.val r) q33 q34 (Tropic.Op.divRow q12 (Scale.R.val r) q32) q288 q318 q358 :) :); have q361 := (Tropic.Mag.weak q12 q37 q40 q39 q34 (Tropic.Pack.spot (Nat.pow 849 21))
                        (Tropic.spot_intro q12 q37 21 q34 849 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 849 18)) (Tropic.spot_intro q12 q37 18 q31 849 rfl rfl) (Classical.byContradiction q360) q319 q65 :);
                        have q387 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 q41 _ q298) _ (@Tropic.Mag.ofUnit q12 q37 q41 _ (@Tropic.Mag.ofMul q12 q37 q29 _ (Tropic.spot_intro q12 q37 16 q29 849 rfl rfl) q30 _
                        (Tropic.spot_intro q12 q37 17 q30 849 rfl rfl) q31 _ (Tropic.spot_intro q12 q37 18 q31 849 rfl rfl) (@Eq.refl (Hy ℝ) q31) (@Tropic.Step.cmp_link q12 q39 q209 q31 q258 q261))) :);
                        have q388 := (Tropic.Mag.plus _ _ _ _ q387 _ (@Tropic.Mag.plus q12 q37 q41 _ (@Tropic.Mag.ofUnit q12 q37 q41 _ (@Tropic.Mag.ofPow q12 q37 q21 _ (Tropic.spot_intro q12 q37 11 q21 849 rfl rfl) q32 _
                        (Tropic.spot_intro q12 q37 19 q32 849 rfl rfl) 8 rfl q273)) _ (@Tropic.Mag.ofUnit q12 q37 q41 _ q309)) :); have q389 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q41 _ q54 _ (@Tropic.Mag.plus q12 q37 q41 _
                        (@Tropic.Mag.ofUnit q12 q37 q41 _ (Tropic.Mag.negUnit _ _ _ q274)) _ (@Tropic.Mag.ofUnit q12 q37 q41 _ (Tropic.Mag.negUnit _ _ _ q282)))) _ q388 :); have q392 := (Tropic.Mag.plus _ _ _ _
                        (@Tropic.Mag.plus q12 q37 q41 _ (@Tropic.Mag.ofUnit q12 q37 q41 _ (Tropic.Mag.negUnit _ _ _ q320)) _ (@Tropic.Mag.times q12 q37 q41 _ (@Tropic.Mag.scaleLB q12 q37 q41 q23 _
                        (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl)) 200)) _ q391 :); have q397 := (fun (q160 : Tropic.Promo q12 true q25 q21) => have q348 := (Tropic.Mag.weak _ _ _ q39 _ _
                        (Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 11 q21 849 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q160) q347 q65 :); have q362 := (Tropic.Mag.plus _ _ _ _
                        (Tropic.Mag.times _ _ _ _ q348 2) _ q361 :); have q372 := (fun (q256 : Tropic.Cmp q12 q39 q29 q2) => have q342 := (fun (q335 : ¬Tropic.Cmp q12 q39 q2 q35) => have q339 := (Tropic.X.D.plus _ _ _ _ _ _ q173
                        (@Tropic.X.D.plus q12 _ q2 _ _ _ (@Tropic.X.D.negate q12 _ q2 q183 _ (@Tropic.X.D.small q12 _ q2 _ q35 q183 q186 q335) q185) q194 q196) q200 :); have q340 := (Tropic.X.D.doneNeg _ _ _ _ _ q339
                        (Tropic.X.NF.atom q12 q2) q201 :); have q341 := (Tropic.Step.sign_zero q12 q2 (Cash.NSARules.nat_nonneg t) q340 :); (Tropic.Step.cmp_link _ _ _ _ q256 q338 q341 :) :); have q343 := (Tropic.Mag.weak q12 q37 q40 q39 q2
                        (Tropic.Pack.spot (Nat.pow 849 23)) (Tropic.spot_intro q12 q37 23 q2 849 rfl rfl) q35 (Tropic.Pack.spot (Nat.pow 849 22)) (Tropic.spot_intro q12 q37 22 q35 849 rfl rfl) (Classical.byContradiction q342)
                        (Tropic.Step.cmp_link _ _ _ _ q256 q338) q65 :); have q344 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 16 q29 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 23 q2 849 rfl rfl) q256 q338 q65 :);
                        have q363 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q343 _ q344) _ q362 :); have q364 := (Tropic.Mag.plus _ _ _ _ q323 _ (Tropic.Mag.plus _ _ _ _ q334 _ q363) :);
                        have q365 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q37 7 q24 849 rfl rfl) _ q364 (@Tropic.checked q12 q37 _ 849 rfl (@Eq.refl Bool true)) :); have q366 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _
                        (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) (@And.left _ _ root_cmp) q72 q365 :); have q367 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q111 _ q366) :); have q368 := (Tropic.Mag.forceMark _ _ _ _ _
                        (Tropic.spot_intro q12 q37 0 q19 849 rfl rfl) _ q367 (@Tropic.checked q12 q37 _ 849 rfl (@Eq.refl Bool true)) :); have q369 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) _ _
                        (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q16 q368 :); have q370 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) _ _
                        (Tropic.spot_intro q12 q37 5 q13 849 rfl rfl) q52 q18 _ q369 (@Tropic.checked q12 q37 _ 849 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q370) :) :);
                        have q373 := (Tropic.X.D.small q12 true q29 true q2 q166 (Tropic.X.NF.atom q12 q2) q372 :); have q385 := (fun (q207 : ¬Tropic.Promo q12 false q29 q36) => have q381 := (Tropic.X.D.plus q12 true q29 q198 q378 q377
                        (Tropic.X.D.negate _ _ _ _ _ q373 q171) (Tropic.X.D.lack q12 q29 false q36 q378 q376 q207) q380 :); have q382 := (Tropic.X.D.doneNeg _ _ _ _ _ q381 (Tropic.X.NF.atom q12 q29) q374 :);
                        have q383 := (Tropic.Step.prod_sign q12 q29 q30 q31 rfl true false q382 q264 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q255) q383 :) :); have q386 := (Tropic.Step.promo_cmp _ _ _ _
                        (Classical.byContradiction q385) :); have q393 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q37 q41 _ (@Tropic.Mag.weak q12 q37 q41 q39 q30 _ (Tropic.spot_intro q12 q37 17 q30 849 rfl rfl) q28 _
                        (Tropic.spot_intro q12 q37 15 q28 849 rfl rfl) (Classical.byContradiction q329) q332 (Tropic.Mag.leftMark _ _ _ _ q42)) _ (@Tropic.Mag.weak q12 q37 q41 q39 q29 _ (Tropic.spot_intro q12 q37 16 q29 849 rfl rfl) q36 _
                        (Tropic.spot_intro q12 q37 24 q36 849 rfl rfl) q386 q338 (Tropic.Mag.leftMark _ _ _ _ q42))) _ (@Tropic.Mag.plus q12 q37 q41 _ (@Tropic.Mag.times q12 q37 q41 _ (@Tropic.Mag.weak q12 q37 q41 q39 q25 _
                        (Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) q21 _ (Tropic.spot_intro q12 q37 11 q21 849 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q160) q347 (Tropic.Mag.leftMark _ _ _ _ q42)) 2) _
                        (@Tropic.Mag.weak q12 q37 q41 q39 q34 _ (Tropic.spot_intro q12 q37 21 q34 849 rfl rfl) q31 _ (Tropic.spot_intro q12 q37 18 q31 849 rfl rfl) (Classical.byContradiction q360) q319
                        (Tropic.Mag.leftMark _ _ _ _ q42))) :); have q394 := (Tropic.Mag.plus _ _ _ _ q389 _ (Tropic.Mag.plus _ _ _ _ q392 _ q393) :); have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q12 q37 24 q36 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) q206 (Tropic.Step.cmp_link _ q39 _ _ q386 q338) _ q394 (@Tropic.checked q12 q37 _ 849 rfl (@Eq.refl Bool true)) :);
                        have q396 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q79) q395 :); (Tropic.Mag.finish _ _ q396 :) :); have q400 := (Tropic.X.D.lack q12 q25 true q21 q399 (Tropic.X.NF.atom q12 q21) q397 :);
                        have q403 := (Tropic.X.D.negate q12 true q25 q399 q402 q400 q401 :); have q422 := (fun (q159 : ¬Tropic.Promo q12 true q25 q22) => have q408 := (Tropic.X.D.lack q12 q25 true q22 (@Cash.Proof.node (Hy ℝ)
                        (Tropic.X.NF.setup q12) q141 q402) q407 q159 :); have q416 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q408 q409) (Tropic.X.D.good _ _ q25 _ _ _ q144 q410) q415 :);
                        have q418 := (Tropic.X.D.plus q12 true q25 q402 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q411 q399) q411 q403 q416 q417 :); have q419 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q12 q23 q25 50 rfl)
                        (Tropic.X.D.doneNeg _ _ _ _ _ q418 q108 q139) :); have q420 := (@Iff.mp (Tropic.Good q12 false false q25) (Tropic.Good q12 false false q23) (Tropic.Step.pow_zero_link q12 q23 q25 99 rfl) q419 :);
                        (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q123) q114 q420 :) :); have q423 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q422) :); have q426 := (Tropic.Mag.weak _ _ _ q39 _ _
                        (Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) _ _ (Tropic.spot_intro q12 q37 6 q22 849 rfl rfl) q423 q347 (Tropic.Mag.leftMark _ _ _ _ q42) :); have q427 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q37 q41 _
                        (@Tropic.Mag.negUnit q12 q37 _ (@Tropic.Mag.ofPow q12 q37 q23 _ (Tropic.spot_intro q12 q37 8 q23 849 rfl rfl) q25 _ (Tropic.spot_intro q12 q37 9 q25 849 rfl rfl) 100 rfl q125))) _ q426 :);
                        have q428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q37 q41 _ q124 100) _ q427 :); have q429 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q37 6 q22 849 rfl rfl) _ _
                        (Tropic.spot_intro q12 q37 1 q17 849 rfl rfl) q158 (Tropic.Step.cmp_link _ q39 _ _ q423 q347) _ (Tropic.Mag.plus _ _ _ _ q425 _ q428) (@Tropic.checked q12 q37 _ 849 rfl (@Eq.refl Bool true)) :);
                        have q430 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q79) q429 :); (Tropic.Mag.finish _ _ q430 :)
                      exact Classical.byContradiction q431)
  · intro U
    simpa only [show Y 0 w = _ from funext fun A => funext fun z => h.start w A z] using
      hb _ (sub U)
  · intro s l U c hc
    let A := S ∪ cut U
    let B := T ∪ cut U
    let d J := d2 (Y s w (A ∪ J)) (fun z => Y s w (B ∪ J) (p z))
    have bd J (g : J ⊆ past (s+1) \ past s) : d J ≤ c := by
      have q : cut U ∪ J ⊆ past t := fun _ z =>
        (HFinset.mem_union.mp z).elim (fun m => sub U m) fun j =>
          past_mono (by (suffices q0 : ∀ (x37 : ℕ), ∀ {x38 : ℕ}, (x37 < x38) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x37 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x38 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q4 q6 q5 :);
                              have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                              have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                              (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat s 1) _ q12 :); have q14 := (Transfer.Prog.models_push _
                              (fun ρ => ℕ) (fixed ℕ) _ (s + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q9.run i)) q14
                              (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q10 q17)) :);
                              (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                            exact Transfer.doneClose _ _ q24); clear t m hb k cut sub keep s l hc A B d g z; intro s t l); omega) (HFinset.mem_sdiff.mp (g j)).1
      simpa only [d,A,B,keep _ q,union_assoc] using hc (cut U ∪ J)
    let a := peek s w
    refine le_trans (b := (d (left s a) + d (rhs s a))/2 + 4*fee r) ?_
      (by linarith only [bd _ (blocks s a).1,bd _ (blocks s a).2.1])
    unfold d d2
    (suffices q0 : ∀ (i : NSA.Obj.El World), e (Y (s + 1) w (S ∪ cut U) i) ((fun z => Y (s + 1) w (T ∪ cut U) (HEquiv.eval p z)) i) ≤ (e (Y s w (A ∪ left s a) i) ((fun z => Y s w (B ∪ left s a) (HEquiv.eval p z)) i) + e (Y s w
       (A ∪ rhs s a) i) ((fun z => Y s w (B ∪ rhs s a) (HEquiv.eval p z)) i)) / 2 + 4 * fee r from (by
        set_option backward.isDefEq.respectTransparency false in
        have q12 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        let q13 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv World World) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty World) World) p
        have q16 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El World) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed ℕ)) (s + 1) q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) (S ∪ cut U) q1 :); have q8 := (Plot.app (Plot.app (Plot.app
          (Plot.app (ly q1) q5) q6) q7) q3 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) (T ∪ cut U) q1 :); have q11 := (fun (q10 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 World World p (q2 q10) :);
          have q14 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q12 q13 q1) q3 :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app (ly q1) q5) q6) q9) (fun i => HEquiv.eval p (q2 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 q14) :); (Plot.app (Plot.app q4 q8) q15 :)
        let q17 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q18 := @legal_fun (NSA.Obj.El World) (fun x => Scale.R G) (internalSpace Dyn) q17 (instLawElInternalSpaceDyn World) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y (s + 1) w (S ∪ cut U) i) (Y (s + 1) w
          (T ∪ cut U) (HEquiv.eval p i))) q16
        have q19 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
        have q20 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
        have q21 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q20)
        have q22 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q19 q21)
        have q23 := @instHFiniteOfTestable _ (@testable_prod _ _ q22 q22)
        have q24 := @instNonemptyElProdObj _ _ (@tape_nonempty Col Row) (@tape_nonempty Col Row)
        let q25 := HDist.measure (HDist.unif World)
        have q26 := @HMeasure.slim_of_testable _ q25 (@testable_prod _ _ q22 q22)
        have q27 := @instModMassMeasure World G (HDist.unif World)
        have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El World) ravg (instSummatorRElReval q25) (fun i => e (Y (s + 1) w (S ∪ cut U) i) (Y (s + 1) w (T ∪ cut U) (HEquiv.eval p i))) q18
        have q44 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El World) (q31 : Plot q30) => have q32 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q29 :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) s q29 :); have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q29 :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) (A ∪ left s a) q29 :); have q36 := (Plot.app (Plot.app (Plot.app
          (ly q29) q33) q34) q35 :); have q37 := (Plot.app (Plot.app (@legal_e G κ C q29) q32) (Plot.app q36 q31) :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) (B ∪ left s a) q29 :); have q39 := (Plot.app (Plot.app (Plot.app
          (ly q29) q33) q34) q38 :); have q41 := (fun (q40 : NSA.Obj.El q29.obj) => @HEquiv.eval._proof_1 World World p (q30 q40) :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q12 q13 q29) q31 :);
          have q43 := (@Plot.app _ _ _ _ _ _ _ _ q39 (fun i => HEquiv.eval p (q30 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q42) :); (Plot.app q37 q43 :)
        have q45 := @legal_fun (NSA.Obj.El World) (fun x => Scale.R G) (internalSpace Dyn) q17 (instLawElInternalSpaceDyn World) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y s w (A ∪ left s a) i) (Y s w (B ∪ left s a)
          (HEquiv.eval p i))) q44
        have q46 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El World) ravg (instSummatorRElReval q25) (fun i => e (Y s w (A ∪ left s a) i) (Y s w (B ∪ left s a) (HEquiv.eval p i))) q45
        have q62 := fun (q47 : Probe) (q48 : NSA.Obj.El q47.obj → NSA.Obj.El World) (q49 : Plot q48) => have q50 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q47 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) s q47 :); have q52 := (@legal_auto _ _ _ (NSA.instAllLegalEl Stream) w q47 :); have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) (A ∪ rhs s a) q47 :); have q54 := (Plot.app (Plot.app (Plot.app
          (ly q47) q51) q52) q53 :); have q55 := (Plot.app (Plot.app (@legal_e G κ C q47) q50) (Plot.app q54 q49) :); have q56 := (@legal_auto _ _ _ (NSA.instAllLegalEl Mask) (B ∪ rhs s a) q47 :); have q57 := (Plot.app (Plot.app (Plot.app
          (ly q47) q51) q52) q56 :); have q59 := (fun (q58 : NSA.Obj.El q47.obj) => @HEquiv.eval._proof_1 World World p (q48 q58) :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q12 q13 q47) q49 :);
          have q61 := (@Plot.app _ _ _ _ _ _ _ _ q57 (fun i => HEquiv.eval p (q48 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q60) :); (Plot.app q55 q61 :)
        have q63 := @legal_fun (NSA.Obj.El World) (fun x => Scale.R G) (internalSpace Dyn) q17 (instLawElInternalSpaceDyn World) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Y s w (A ∪ rhs s a) i) (Y s w (B ∪ rhs s a)
          (HEquiv.eval p i))) q62
        have q64 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El World) ravg (instSummatorRElReval q25) (fun i => e (Y s w (A ∪ rhs s a) i) (Y s w (B ∪ rhs s a) (HEquiv.eval p i))) q63
        have q65 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q66 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
        have q67 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q26) (4 * fee r) rfl
        have q68 := Sums.add _ (Sums.div _ 2 (Sums.add _ q46 q64)) q67
        have q69 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q26 q27 _ (@instSupportSupp World q25)
        have q70 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q28 q68 True.intro q0)); intro z
    have l' := l.trans_le m
    exact (perturb h.charge.dim (h.unit ..) (h.unit ..) (add_le_add
      (h.step s l' w A z) (h.step s l' w B (p z)))).trans
        (add_le_add (Flag.d_mid_diag_sq ..) (by apply le_of_eq; ring))

theorem renamed {t} (m : t ≤ rounds) (w) (S : Mask) (p : HPerm Col)
    (fix : ∀ i, i ∈ past t → p i = i) :
    d2 (Y t w S) (fun z => Y t w (himage p S) (act (ren p) z)) ≤ 3 * dust r := by
  rw [show 3*dust r = 2*dust r + dust r by ring]
  apply h.stability m
  intro U s
  have k : himage p (S ∪ U) = himage p S ∪ U := by
    (suffices q0 : ∀ (capture : ℕ), ∀ (x19 : Finset (Fin capture)), ∀ (x20 : Fin capture ≃ Fin capture), (∀ i ∈ x19, DFunLike.coe x20 i = i) → ∀ (x22 : Finset (Fin capture)), (∀ ⦃i : Fin capture⦄, i ∈ x22 → i ∈ x19) → ∀ (x24 : Finset
       (Fin capture)), @Eq (Finset (Fin capture)) (@Finset.map (Fin capture) (Fin capture) (Equiv.toEmbedding x20) (@Union.union (Finset (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable (a = b))) x24 x22))
       (@Union.union (Finset (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable (a = b))) (Finset.map (Equiv.toEmbedding x20) x24) x22) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q25 := HFinset Col
        have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q91 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run i)))) (q11 : Rep q9.stage (past t) q10) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run i))) q12 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q90 := (fun
          (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q15.run i))) ≃ Fin (q2 (q9.run (q15.run i)))) (q17 : Rep q15.stage p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _
          (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q34 := (fun (q20 : NSA.Obj.El Col)
          (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q15.run (q21.run i))))) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run
          (q15.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx q3 q9) q15) q21))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q25 _ (past t) _ (fun i => q10 (q15.run (q21.run i))) q24 (Rep.reidx (Rep.reidx q11 q15) q21) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q20 _ q22 q26 q23 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _
          (fun i => Fin (q2 (q9.run (q15.run (q21.run i))))) q24 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx q3 q9) q15) q21))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Col Col) _ p _ (fun i => q16 (q21.run i)) q29 (@Rep.reidx _ _ _ p q16 q17 q21) :); have q31 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) Col _ q20 _ q22 q30 q23 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 Col Col p q20) _ q31 :); have q33 := (Transfer.tr_eq _ _ (HEquiv.eval p q20) _ _ _ q32 q23 :);
          (Transfer.tr_arrow _ _ _ _ q28 q33 :) :); have q35 := (Transfer.tr_all Col _ (fun i => i ∈ past t → HEquiv.eval p i = i) (fun i i_1 => i_1 ∈ q10 (q15.run i) → DFunLike.coe (q16 i) i_1 = i_1) q19 q34 :); have q89 := (fun
          (q36 : Reidx q15.stage) (q37 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ q10 (q15.run (q36.run i)), DFunLike.coe (q16 (q36.run i)) i_1 = i_1) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2
          (q9.run (q15.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ _ _
          (Rep.reidx (Rep.reidx q3 q9) q15) q36))) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q38 :); have q88 := (fun (q40 : Reidx q36.stage) (q41 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run (q15.run
          (q36.run (q40.run i))))))) (q42 : Rep q40.stage U q41) => have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q36) q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2
          (q9.run (q15.run (q36.run (q40.run i))))) (@Transfer.Prog.models_empty q40.stage) q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q57 := (fun (q46 : NSA.Obj.El Col) (q47 : Reidx q40.stage)
          (q48 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q15.run (q36.run (q40.run (q47.run i))))))) (q49 : Rep q47.stage q46 q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q15.run
          (q36.run (q40.run (q47.run i))))))) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q47.stage)
          (@Rep.reidx _ _ _ _ _ q43 q47))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q25 _ U _ (fun i => q41 (q47.run i)) q50 (@Rep.reidx _ _ _ U q41 q42 q47) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) Col _ q46 _ q48 q51 q49 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q25 _ (past t) _ (fun i => q10 (q15.run (q36.run
          (q40.run (q47.run i))))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q11 q15) q36) q40) q47) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q46 _ q48 q54 q49 :);
          have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q55 :); (Transfer.tr_arrow _ _ _ _ q53 q56 :) :); have q58 := (Transfer.tr_all Col _ (fun ⦃i⦄ => i ∈ U → i ∈ past t) (fun i ⦃i_1⦄ => i_1 ∈ q41 i → i_1 ∈ q10
          (q15.run (q36.run (q40.run i)))) q45 q57 :); have q87 := (fun (q59 : Reidx q40.stage) (q60 : ∀ (i : ShelfModel.Sample) ⦃i_1 : Fin (q2 (q9.run (q15.run (q36.run (q40.run (q59.run i))))))⦄, i_1 ∈ q41 (q59.run i) → i_1 ∈ q10 (q15.run
          (q36.run (q40.run (q59.run i))))) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q15.run (q36.run (q40.run (q59.run i))))))) (@Transfer.Prog.models_empty q59.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ _ _ _ _ q43 q59))) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Finset ρ.2) _ _ q61 :); have q86 := (fun (q63 : Reidx q59.stage) (q64 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q9.run (q15.run (q36.run (q40.run (q59.run (q63.run i))))))))) (q65 : Rep q63.stage S q64) =>
          have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q9.run (q15.run (q36.run (q40.run (q59.run (q63.run i))))))) (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q43 q59) q63) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Col _ (fun i => Fin (q2 (q9.run (q15.run (q36.run
          (q40.run (q59.run (q63.run i)))))))) (@Transfer.Prog.models_empty q63.stage) q67 :); have q69 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q36) q40) q59) q63 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm Col) _ p _ (fun i => q16 (q36.run (q40.run (q59.run (q63.run i))))) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset ρ.2) q25 _ S _ q64 q68 q65 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q25 _ U _ (fun i => q41 (q59.run (q63.run i))) q71 (Rep.reidx (@Rep.reidx _ _ _ U q41 q42 q59) q63) :);
          have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col S U) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q25 _ (S ∪ U) _ (fun (i : ShelfModel.Sample) => @Union.union (Finset
          (Fin (q2 (q9.run (q15.run (q36.run (q40.run (q59.run (q63.run i))))))))) (@Finset.instUnion (Fin (q2 (q9.run (q15.run (q36.run (q40.run (q59.run (q63.run i)))))))) (fun a b => Classical.propDecidable (a = b))) (q64 i) (q41
          (q59.run (q63.run i)))) q70 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Col p (S ∪ U)) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q25 _ S _ q64 q70 q65 :);
          have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Col p S) _ q76 :); have q78 := (@Transfer.Prog.models_push q63.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q25 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty Col) (himage p S) (fun i => ⟨PUnit.unit, Fin (q2 (q9.run (q15.run (q36.run (q40.run (q59.run (q63.run i)))))))⟩) (fun i => Finset.map (Equiv.toEmbedding (q16 (q36.run (q40.run (q59.run (q63.run i))))))
          (q64 i)) q68 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q25 _ U _ (fun i => q41 (q59.run (q63.run i))) q78 (Rep.reidx (@Rep.reidx _ _ _ U q41 q42 q59) q63) :);
          have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col (himage p S) U) _ q79 :); have q81 := (Transfer.tr_eq _ _ (himage p (S ∪ U)) _ _ _ q75 q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => q0 _ _ _
          (q37 (q40.run (q59.run (q63.run q82)))) _ (q60 (q63.run q82)) (q64 q82) :); (Transfer.doneBase q63.stage _ (Transfer.finish _ _ q81 q84) :) :); (Transfer.discharge _ _ Mask _ _ q62 q86 :) :);
          (Transfer.dischargeProof _ _ _ s _ q58 q87 :) :); (Transfer.discharge _ _ Mask _ _ q39 q88 :) :); (Transfer.dischargeProof _ _ _ fix _ q35 q89 :) :); (Transfer.discharge _ _ (HPerm Col) _ _ q14 q90 :) :);
          (Transfer.discharge _ _ Mask _ _ q8 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :)
        exact Transfer.doneClose _ _ q94); clear S p fix U s; intro capture capture p fix U s S)
    ext
    simp
    grind
  have e := pad_compare h.charge p (S := S ∪ U) (T := himage p S ∪ U)
    (by rw [k]; intro _; exact id)
  rw [k] at e -- simplify
  have z (A : Mask) : HFinset.card (A \ A) = 0 := by (suffices q0 : ∀ (capture : ℕ), ∀ (x23 : Finset (Fin capture)), @Eq ℕ (@Finset.card (Fin capture) (@sdiff (Finset (Fin capture)) (@Finset.instSDiff (Fin capture) (fun a b =>
                                                        Classical.propDecidable (a = b))) x23 x23)) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           Finset ρ.2) _ _ q6 :); have q21 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage A q9) =>
                                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage)
                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :);
                                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ A _ q9 q11 q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2)
                                                           (HFinset Col) _ A _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSDiffEl._proof_1 Col A A) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Finset ρ.2) (HFinset Col) _ (A \ A) _ (fun (i : ShelfModel.Sample) => @sdiff (Finset (Fin (q2 (q8.run i)))) (@Finset.instSDiff (Fin (q2 (q8.run i))) (fun a b =>
                                                           Classical.propDecidable (a = b))) (q9 i) (q9 i)) q11 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col (A \ A)) _ q15 :);
                                                           have q17 := (Transfer.tr_eq _ _ (HFinset.card (A \ A)) _ _ _ q16 (@Transfer.tr_std q8.stage ℕ 0) :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 (q8.run q18)) (q9 q18) :);
                                                           (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ Mask _ _ q7 q21 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                         exact Transfer.doneClose _ _ q24); clear A; intro capture A); simp
  simpa [cap,z,dust] using e

theorem gated {t} (m : t ≤ rounds) (w) (S : Mask) (c : Col)
    (gate : ∀ U, U ⊆ past t → Pure (f c) (S ∪ U)) :
    cost (Y t w S) (act (align (f c))) ≤ 2 * dust r := by
  rw [two_mul]
  exact h.stability m w S S _ (fun U s => pad_file h.charge _ c (gate U s))

omit h in
theorem mask_cols (S : Mask) : (HFinset.card S:ℝˢ) ≤ cols := by
  (suffices q0 : ∀ (capture : ℕ) (S : Finset (Fin capture)), LE.le (α := ℝ) (Nat.cast (Finset.card S)) (Nat.cast capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card S)
      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q24 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage S q9) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ S _ q9 q12 q10 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col S) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i => Finset.card (q9 i))
        (@Transfer.Prog.models_empty q8.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card S)) _ (fun i => Nat.cast (Finset.card (q9 i))) (@Transfer.Prog.models_empty q8.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q15) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast cols) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast cols) _ (fun i => Nat.cast (q2 (q8.run i))) q16 q18 :);
        have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q2 (q8.run q21)) (q9 q21) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q20 q22) :) :);
        (Transfer.discharge _ _ Mask _ _ q7 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
      exact Transfer.doneClose _ _ q27); clear S; intro capture S); exact_mod_cast (S.card_le_univ.trans (by simp))

theorem nested {t} (m : t ≤ rounds) (w) {S T : Mask} (n : S ⊆ T) :
    d2 (Y t w S) (Y t w T) ≤ 3*dust r + 8 * (cap G (T \ S) * (2^80*r)) := by
  have b := h.stability m w S T (act (ren 1))
    (b := 2*dust r + 8 * (cap G (T \ S) * (2^80*r))) ?_
  · simp only [act_ren_id] at b
    exact b.trans (by apply le_of_eq; ring)
  · intro U _
    have st : himage 1 (S ∪ U) ⊆ T ∪ U := by
      rw [himage_id]; intro i; simp; exact Or.imp (fun m => n m) id
    have a := pad_compare h.charge 1 st
    rw [himage_id] at a
    apply a.trans
    have c : cap G ((T ∪ U) \ (S ∪ U)) ≤ cap G (T \ S) := by
      unfold cap
      suffices HFinset.card ((T ∪ U) \ (S ∪ U)) ≤ HFinset.card (T \ S) by
        (set_option backward.isDefEq.respectTransparency false in
         let q2 : (Hy ℝ) := hnatCast (HFinset.card ((T ∪ U) \ (S ∪ U)))
         let q3 := Scale.res G q2
         let q4 : (Hy ℝ) := hnatCast (HFinset.card (T \ S))
         let q5 := Scale.res G q4
         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
         let q9 := Slack 700000000
         let q10 := Tropic.Step.zero q8
         have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q8 q9 true q6)
         let q13 := Tropic.Step.one q8
         have q14 := Tropic.Step.cmp_link q8 (Scale.v root) q9 q13 (@And.right _ _ (@SlackS_cmp _)) q12
         let q15 := Tropic.Step.cost q8 (Scale.v root)
         let q16 := Q 509999999
         let q17 := Scale.R.val q5
         let q18 := q4 - q17
         let q19 := Scale.R.val q3
         let q20 := Tropic.Op.sub q8 q19 q17
         let q21 : (Hy ℝ) := hnatCast Current.base
         let q22 := Tropic.Step.cost q8 q21
         let q23 : (Hy ℝ) := hnatCast (HFinset.card (T \ S))
         let q24 := q21 ^ 100
         let q25 := q2 - q19
         let q26 : (Hy ℝ) := hnatCast (HFinset.card ((T ∪ U) \ (S ∪ U)))
         let q27 : (Tropic.Basis q8) := { base := 407, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q15) (Tropic.fork q8 1 (fun h => q13) fun h => Scale.v root)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q16)
                                            fun h => Tropic.Step.cost q8 q16) (Tropic.fork q8 5 (fun h => q9) fun h => q18))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => q20) (Tropic.fork q8 8 (fun h => q22) fun h => q21))
           (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q23) fun h => q24) (Tropic.fork q8 12 (fun h => q25) fun h => q26))) }
         have q28 := Tropic.spot_intro q8 q27 4 (Tropic.Step.cost q8 q16) 407 rfl rfl
         let q29 := Tropic.Step.two q8
         let q30 := Tropic.Mag.join q8 q29 q16
         let q31 := Tropic.Mag.join q8 q30 (Scale.v G)
         have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q31)
         have q33 := Tropic.Mag.marked _ _ _ _ _ q28 (Tropic.Mag.rightMark _ _ _ _ q32)
         have q36 := fun (q34 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q10 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q16 true q34)
         have q37 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q8 q27 3 q16 407 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q8 q16) q36 (Tropic.Mag.leftMark _ _ _ _ q32)
         have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q13 407 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q33 _ q37)
         have q39 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q16 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
         have q40 := Tropic.checked q8 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 1)) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 3))))))) 407 rfl rfl
         have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 3 q16 407 rfl rfl) q39 q14 _ q38 q40
         have q42 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q9 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
         have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl)
         have q44 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q43)
         have q45 := Tropic.spot_intro q8 q27 2 (Scale.v root) 407 rfl rfl
         have q47 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q30)
         have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q47) _ (@Tropic.Mag.weak q8 q27 q30 q29 q16 _ (Tropic.spot_intro q8 q27 3 q16 407 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q8 q16) q36
           (@Tropic.Mag.leftMark q8 q30 q29 q16 (Tropic.Mag.rootMark q8 q30)))
         have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q43) _ q48
         have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 3 q16 407 rfl rfl) q39 q14 _ q49 q40
         have q51 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q43)
         have q54 := fun (q52 : Tropic.Good q8 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
         have q55 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q30)
         have q61 := fun (q46 : Tropic.Cmp q8 q29 q15 q13) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q15 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) q46 q54 q55 :);
           have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q15 407 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q56) (@Tropic.checked q8 q27 _ 407 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q8 q27 5 q9 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 5 q9 407 rfl rfl) q42 q14 _ q58 (@Tropic.checked q8 q27 _ 407 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q59) :)
         have q62 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q61) q54
         have q63 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q31)
         have q64 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) (root_le h) q62 q63
         have q65 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q8 q27 0 q15 407 rfl rfl) _ _ q45 (Tropic.Step.cost_ub _ _ q61) q54 (Tropic.Mag.leftMark _ _ _ _ q32)
         have q66 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q64 _ q65)
         have q67 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 0 q15 407 rfl rfl) _ q66 (@Tropic.checked q8 q27 _ 407 rfl rfl)
         have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 5 q9 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q67
         have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 5 q9 407 rfl rfl) q42 q14 _ q68 (@Tropic.checked q8 q27 _ 407 rfl rfl)
         let q71 : (Hy ℝ) := hnatCast cols
         let q72 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q71 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
         have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q74 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
         let q75 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q74
         have q76 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q75
         have q77 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q73 q76
         have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q23 q71) (Tropic.X.NF.atom q8 q23) (Tropic.X.NF.atom q8 q71) q77
         have q79 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q23 q71)) (Tropic.Op.leSub q8 q23 q71) (mask_cols (T \ S))
         have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
         let q82 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q74
         have q83 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q75 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q72) q82 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q72) (@Cash.Proof.z (Hy ℝ)
           (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q80 q73 q81
         have q84 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q78 q79) q83
         have q85 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
         have q86 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 1 1 q85
         have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
         let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
         have q89 := Tropic.X.NF.powDouble _ q88 1 _ _ (@Tropic.X.NF.powFirst q8 _) q87
         have q90 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 2 1 q85
         have q91 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
         have q92 := Tropic.X.NF.powStep q8 q88 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf
           (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q89 q91
         have q93 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 3 3 q85
         have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
         have q95 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 6 6 q85
         have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
         have q97 := Tropic.X.NF.powDouble _ q88 6 _ _ (Tropic.X.NF.powDouble _ q88 3 _ _ q92 q94) q96
         have q98 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 12 12 q85
         have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
         have q100 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 24 1 q85
         have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
         let q102 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
         let q103 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
         have q104 := Tropic.X.NF.powStep q8 q88 24 q102 q103 (Tropic.X.NF.powDouble _ q88 12 _ _ q97 q99) q101
         have q105 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 25 25 q85
         have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
         have q107 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q21 _ _ _ 50 50 q85
         have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
         have q109 := Tropic.X.NF.powDouble _ q88 50 _ _ (Tropic.X.NF.powDouble _ q88 25 _ _ q104 q106) q108
         let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
         let q111 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q110
         have q112 := Tropic.X.NF.powEnd q8 q21 q24 100 q88 q111 rfl (Tropic.X.NF.atom q8 q21) q109
         have q115 := Tropic.Mag.weak q8 q27 q30 q29 q15 (Tropic.Pack.spot (Nat.pow 407 0)) (Tropic.spot_intro q8 q27 0 q15 407 rfl rfl) (Scale.v root) (Tropic.Pack.spot (Nat.pow 407 2)) q45 (Tropic.Step.cost_ub _ _ q61) q54 q55
         have q118 := fun (q116 : Tropic.Good q8 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q116)
         have q127 := fun (q114 : Tropic.Cmp q8 q29 q22 q13) => have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 8 q22 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) q114 q118 q55 :);
           have q120 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 8 q22 407 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q119) (@Tropic.checked q8 q27 _ 407 rfl rfl) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
           (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) (@And.left _ _ root_cmp) q62 q120 :); have q122 := (Tropic.Mag.plus q8 q27 q30 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 2)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 407 0)))) q115 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 407 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 407 2)))) q121 :); have q123 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro q8 q27 0 q15 407 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q122) (@Tropic.checked q8 q27 _ 407 rfl rfl) :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 5 q9 407 rfl rfl) _ _
           (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q123 :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) _ _
           (Tropic.spot_intro q8 q27 5 q9 407 rfl rfl) q42 q14 _ q124 (@Tropic.checked q8 q27 _ 407 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q125) :)
         have q128 := Tropic.Mag.weak q8 q27 q31 q29 q22 (Tropic.Pack.spot (Nat.pow 407 8)) (Tropic.spot_intro q8 q27 8 q22 407 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 407 9)) (Tropic.spot_intro q8 q27 9 q21 407 rfl rfl)
           (Tropic.Step.cost_ub _ _ q127) q118 (Tropic.Mag.leftMark _ _ _ _ q32)
         have q129 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q127) q118
         have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 9 q21 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) (@And.right _ _ root_cmp) q129 q67
         have q131 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q128 _ q130)
         have q132 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q27 8 q22 407 rfl rfl) _ q131 (@Tropic.checked q8 q27 _ 407 rfl rfl)
         have q133 := Tropic.Mag.marked q8 q27 q31 q21 (Tropic.Pack.spot (Nat.pow 407 8)) (Tropic.spot_intro q8 q27 8 q22 407 rfl rfl) q132
         have q134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q43) _ (Tropic.Mag.times _ _ _ _ q133 100)
         have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q144 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q72)
         have q145 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q143 q144
         have q146 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q71 q24) (Tropic.X.NF.atom q8 q71) q112 q145
         have q147 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q71 q24) cols_cast)
         have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q143 q148 q81
         have q150 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q146 q147) q149
         have q151 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q72)
         have q152 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q143 q151
         have q154 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q82
         have q155 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q8) q82 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q72) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q72) (@Cash.Proof.z (Hy ℝ)
           (Tropic.X.NF.setup q8)) q82 q148 q154
         have q156 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q159 := fun (q70 : ¬Tropic.Cmp q8 (Scale.v G) q23 q13) => have q140 := (fun (q113 : Tropic.Cmp q8 q29 q23 q24) => have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q27 10 q23 407 rfl rfl) _ _
           (Tropic.spot_intro q8 q27 11 q24 407 rfl rfl) q113 (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.leftMark _ _ _ _ q32) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q27 q31 _ (@Tropic.Mag.ofPow q8 q27 q21 _
           (Tropic.spot_intro q8 q27 9 q21 407 rfl rfl) q24 _ (@Tropic.spot_intro q8 q27 11 q24 407 rfl rfl) 100 rfl q129)) _ q135 :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 q31 _
           (@Tropic.Mag.weak q8 q27 q31 q29 q21 _ (Tropic.spot_intro q8 q27 9 q21 407 rfl rfl) q22 _ (Tropic.spot_intro q8 q27 8 q22 407 rfl rfl) (@Tropic.Step.cost_lb q8 q21) q129 (Tropic.Mag.leftMark _ _ _ _ q32)) 100) _ q136 :);
           have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 10 q23 407 rfl rfl) q70 q14 _ (Tropic.Mag.plus _ _ _ _ q134 _ q137)
           (@Tropic.checked q8 q27 _ 407 rfl rfl) :); have q139 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q69) q138 :); (Tropic.Mag.finish _ _ q139 :) :);
           have q141 := (Tropic.X.D.small q8 true q23 true q24 q111 q112 q140 :); have q153 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q141 q142) q150 q152 :); have q157 := (Tropic.X.D.doneNeg q8 true q23 q82 q75
           (Tropic.X.D.plus _ _ _ _ _ _ q84 q153 q155) (Tropic.X.NF.atom q8 q23) q156 :); have q158 := (Tropic.Step.sign_zero q8 q23 (Cash.NSARules.nat_nonneg (HFinset.card (T \ S))) q157 :); (Tropic.Step.cmp_z _ _ _ _ q70 q158 :)
         have q160 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q159)
         have q161 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q18) (@Iff.refl _) q160
         let q163 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
         let q164 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q163
         have q165 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q164
         have q166 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q156 q165
         have q167 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q26 q23) (Tropic.X.NF.atom q8 q26) (Tropic.X.NF.atom q8 q23) q166
         have q168 := Tropic.X.Map.weak q8 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card ((T ∪ U) \ (S ∪ U))) (HFinset.card (T \ S))
         have q169 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q26 q23)) q168 this
         have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q171 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q82 q164 q75 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q163) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
           (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q156 q170 q81
         have q172 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q167 q169) q171
         have q175 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q73 q165
         have q176 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q26 q71) (Tropic.X.NF.atom q8 q26) (Tropic.X.NF.atom q8 q71) q175
         have q177 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q26 q71)) (Tropic.Op.leSub q8 q26 q71) (mask_cols ((T ∪ U) \ (S ∪ U)))
         have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q73 q170 q81
         have q179 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q26 _ _ _ q176 q177) q178
         have q187 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q163)
         have q188 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q148 q187
         have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q192 := fun (q174 : ¬Tropic.Cmp q8 (Scale.v G) q26 q13) => have q184 := (fun (q180 : Tropic.Cmp q8 q29 q26 q24) => have q181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q27 q31 _ (@Tropic.Mag.weak q8 q27 q31 q29 q21 _
           (Tropic.spot_intro q8 q27 9 q21 407 rfl rfl) q22 _ (Tropic.spot_intro q8 q27 8 q22 407 rfl rfl) (@Tropic.Step.cost_lb q8 q21) q129 (Tropic.Mag.leftMark _ _ _ _ q32)) 100) _ (@Tropic.Mag.plus q8 q27 q31 _
           (@Tropic.Mag.ofUnit q8 q27 q31 _ (@Tropic.Mag.ofPow q8 q27 q21 _ (Tropic.spot_intro q8 q27 9 q21 407 rfl rfl) q24 _ (Tropic.spot_intro q8 q27 11 q24 407 rfl rfl) 100 rfl q129)) _ (@Tropic.Mag.weak q8 q27 q31 q29 q26 _
           (Tropic.spot_intro q8 q27 13 q26 407 rfl rfl) q24 _ (Tropic.spot_intro q8 q27 11 q24 407 rfl rfl) q180 (@Tropic.Step.cmp_z q8 _ q26 q13 q174) (Tropic.Mag.leftMark _ _ _ _ q32))) :); have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 13 q26 407 rfl rfl) q174 q14 _ (Tropic.Mag.plus _ _ _ _ q134 _ q181) (@Tropic.checked q8 q27 _ 407 rfl rfl) :); have q183 := (Tropic.Mag.joinOut _ _ _ _
           (Tropic.Mag.joinOut _ _ _ _ q41 q69) q182 :); (Tropic.Mag.finish _ _ q183 :) :); have q185 := (Tropic.X.D.small q8 true q26 true q24 q111 q112 q184 :); have q186 := (Tropic.X.D.plus _ _ _ _ _ _
           (Tropic.X.D.negate _ _ _ _ _ q185 q142) (@Tropic.X.D.negate q8 _ q26 _ _ (@Tropic.X.D.good q8 _ q26 _ _ _ q146 q147) q149) q152 :); have q190 := (Tropic.X.D.doneNeg q8 true q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
           (⟨0, 1, 0⟩) q163) q164 (Tropic.X.D.plus _ _ _ _ _ _ q179 q186 q188) (Tropic.X.NF.atom q8 q26) q189 :); have q191 := (Tropic.Step.sign_zero q8 q26 (@Cash.NSARules.nat_nonneg _) q190 :); (Tropic.Step.cmp_z _ _ _ _ q174 q191 :)
         have q193 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q192)
         have q194 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q25) (@Iff.refl _) q193
         have q199 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.val G q3) (XRTrop.val G q5) (Tropic.Op.subRow q8 q19 q17)
         have q200 := Tropic.spot_intro q8 q27 1 q13 407 rfl rfl
         have q201 := Tropic.spot_intro q8 q27 7 q20 407 rfl rfl
         let q208 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
         have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q210 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q209 q165
         have q211 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q26 q19) (Tropic.X.NF.atom q8 q26) (Tropic.X.NF.atom q8 q19) q210
         let q212 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q208
         let q213 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q212 q164
         have q214 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q75
         let q215 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
         have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q217 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q216 q214
         have q218 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q23 q17) (Tropic.X.NF.atom q8 q23) (Tropic.X.NF.atom q8 q17) q217
         have q220 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q216 q80 q81
         let q221 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q215
         have q222 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q213 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q221 q82)
         have q224 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q221
         have q225 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q221 q82 q75 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q221 q80 q224
         have q226 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q221 q212
         have q227 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q212
         have q228 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q212 q164 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q163) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q212 q189 q227
         have q229 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q225 q228 q226
         have q230 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q208)
         have q231 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q216 q230
         have q232 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q19 q17) (Tropic.X.NF.atom q8 q19) (Tropic.X.NF.atom q8 q17) q231
         have q233 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q234 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q221 q212 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q215) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q208) (@Cash.Proof.z (Hy ℝ)
           (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q233 q209 q81
         have q241 := fun (q1 : ¬q3 ≤ q5) => have q197 := (fun (q195 : Tropic.Good q8 false false q20) => have q196 := (@Iff.mpr _ (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 q19 q17) (Tropic.Step.of_zero _ _ true q195) :); (q1
           (Iff.mpr (@RTrop.le G q3 q5) q196) :) :); have q202 := (Tropic.X.G.lower _ _ _ q199 rfl q197 :); have q203 := (Tropic.Mag.weak q8 q27 q31 (Scale.v G) q13 (Tropic.Pack.spot (Nat.pow 407 1)) q200 q20 (Tropic.Pack.spot
           (Nat.pow 407 7)) q201 q202 q14 q63 :); have q207 := (fun (q173 : Tropic.Promo q8 false q20 q25) => have q198 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q173) q197 :);
           have q204 := (Tropic.Mag.weak _ _ _ q29 _ _ q201 _ _ (Tropic.spot_intro q8 q27 12 q25 407 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q173) q197 (Tropic.Mag.leftMark _ _ _ _ q32) :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q8 q27 12 q25 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) q194 q198 _ (Tropic.Mag.plus _ _ _ _ q203 _ q204) (@Tropic.checked q8 q27 _ 407 rfl rfl) :); have q206 := (Tropic.Mag.joinOut _ _ _ _
           (Tropic.Mag.joinOut _ _ _ _ q41 q69) q205 :); (Tropic.Mag.finish _ _ q206 :) :); have q237 := (fun (q162 : ¬Tropic.Promo q8 true q20 q18) => have q219 := (Tropic.X.D.lack q8 q20 true q18 (@Cash.Proof.node (Hy ℝ)
           (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q215) q75) q218 q162 :); have q223 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack q8 q20 false q25 q213 q211 q207)
           (Tropic.X.D.negate _ _ _ _ _ q219 q220) q222 :); have q235 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q172 q223 q229) q232 q234 :); have q236 := (@Iff.mpr _ (Tropic.Good q8 true true q20)
           (Tropic.Op.leSub q8 q19 q17) q235 :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q236) :) :); have q238 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q8 q27 6 q18 407 rfl rfl) _ _ (Tropic.spot_intro q8 q27 1 q13 407 rfl rfl) q161 (Tropic.Step.cmp_link _ q29 _ _ q238 q197) _ (@Tropic.Mag.plus q8 q27 q31 _ q203 _
           (@Tropic.Mag.weak q8 q27 q31 q29 q20 _ q201 q18 _ (Tropic.spot_intro q8 q27 6 q18 407 rfl rfl) q238 q197 (Tropic.Mag.leftMark _ _ _ _ q32))) (@Tropic.checked q8 q27 _ 407 rfl rfl) :); have q240 := (Tropic.Mag.joinOut _ _ _ _
           (Tropic.Mag.joinOut _ _ _ _ q41 q69) q239 :); (Tropic.Mag.finish _ _ q240 :)
         exact Classical.byContradiction q241)
      (suffices q0 : ∀ (capture : ℕ), ∀ {x22 : Finset (Fin capture)}, ∀ (x23 : Finset (Fin capture)), ∀ {x24 : Finset (Fin capture)}, @LE.le ℕ _ (@Finset.card (Fin capture) (@sdiff (Finset (Fin capture)) (@Finset.instSDiff (Fin capture)
         (fun a b => Classical.propDecidable (a = b))) (@Union.union (Finset (Fin capture)) (@Finset.instUnion (Fin capture) (fun a b => Classical.propDecidable (a = b))) x22 x23) (@Union.union (Finset (Fin capture)) (@Finset.instUnion
         (Fin capture) (fun a b => Classical.propDecidable (a = b))) x24 x23))) (@Finset.card (Fin capture) (@sdiff (Finset (Fin capture)) (@Finset.instSDiff (Fin capture) (fun a b => Classical.propDecidable (a = b))) x22 x24)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q23 := HFinset Col
          let q24 := (T ∪ U) \ (S ∪ U)
          have q26 := @HFinset.instSDiffEl._proof_1 Col (T ∪ U) (S ∪ U)
          have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
            have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q50 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run i)))) (q10 : Rep q8.stage T q9) =>
            have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q49 := (fun
            (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run (q13.run i))))) (q15 : Rep q13.stage U q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run
            (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q18 :); have q48 := (fun
            (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (q22 : Rep q20.stage S q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _
            (fun i => Fin (q2 (q8.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage)
            (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q13) q20))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ T _ (fun i => q9 (q13.run (q20.run i))) q25 (Rep.reidx (Rep.reidx q10 q13) q20) :);
            have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q23 _ U _ (fun i => q14 (q20.run i)) q27 (Rep.reidx q15 q20) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col T U) _ q28 :);
            have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ (T ∪ U) _ (fun (i : ShelfModel.Sample) => @Union.union (Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run
            (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q20.run i))) (q14 (q20.run i))) q25 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ S _ q21 q25 q22 :);
            have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q23 _ U _ (fun i => q14 (q20.run i)) q31 (Rep.reidx q15 q20) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 Col S U) _ q32 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q23 _ (S ∪ U) _ (fun (i : ShelfModel.Sample) => @Union.union (Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instUnion (Fin (q2 (q8.run (q13.run
            (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (q21 i) (q14 (q20.run i))) q30 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ q24 _ (fun (i : ShelfModel.Sample) => @sdiff (Finset (Fin
            (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instSDiff (Fin (q2 (q8.run (q13.run (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (@Union.union (Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instUnion
            (Fin (q2 (q8.run (q13.run (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q20.run i))) (q14 (q20.run i))) (@Union.union (Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instUnion (Fin (q2
            (q8.run (q13.run (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (q21 i) (q14 (q20.run i)))) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q34) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.card._proof_1 Col q24) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q24) _ (fun (i : ShelfModel.Sample) => @Finset.card (Fin (q2 (q8.run (q13.run (q20.run i))))) (@sdiff
            (Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instSDiff (Fin (q2 (q8.run (q13.run (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (@Union.union (Finset (Fin (q2 (q8.run (q13.run (q20.run i))))))
            (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q20.run i))) (q14 (q20.run i))) (@Union.union (Finset (Fin (q2 (q8.run (q13.run (q20.run i))))))
            (@Finset.instUnion (Fin (q2 (q8.run (q13.run (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (q21 i) (q14 (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q36 :); have q38 := (Transfer.Prog.models_push _
            (fun ρ => Finset ρ.1.2) q23 _ S _ q21 q27 q22 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSDiffEl._proof_1 Col T S) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q23 _ (T \ S) _
            (fun (i : ShelfModel.Sample) => @sdiff (Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instSDiff (Fin (q2 (q8.run (q13.run (q20.run i))))) (fun a b => Classical.propDecidable (a = b))) (q9 (q13.run (q20.run i)))
            (q21 i)) q25 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Col (T \ S)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (T \ S)) _ (fun
            (i : ShelfModel.Sample) => @Finset.card (Fin (q2 (q8.run (q13.run (q20.run i))))) (@sdiff (Finset (Fin (q2 (q8.run (q13.run (q20.run i)))))) (@Finset.instSDiff (Fin (q2 (q8.run (q13.run (q20.run i))))) (fun a b =>
            Classical.propDecidable (a = b))) (q9 (q13.run (q20.run i))) (q21 i))) q37 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => @q0 (q2 (q8.run
            (q13.run (q20.run q44)))) (q9 (q13.run (q20.run q44))) (q14 (q20.run q44)) (q21 q44) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q43 q46) :) :); (Transfer.discharge _ _ Mask _ _ q19 q48 :) :);
            (Transfer.discharge _ _ Mask _ _ q12 q49 :) :); (Transfer.discharge _ _ Mask _ _ q7 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
          exact Transfer.doneClose _ _ q53); rename_i qc0; clear S T n U qc0 st a; intro capture T U S)
      apply Finset.card_le_card; intro; simp; tauto
    have rp := h.charge.pos
    gcongr
    exact le_rfl
