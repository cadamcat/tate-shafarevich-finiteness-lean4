-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Green.Local
public import OAI.NumberTheory.ShaFiniteness.Green.Asum

/-!
# Canonical height and its properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

open Real

lemma cofinite_good (E : Geo) : ∀ᶠ p in cofinite, E.Good p := by
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    ((Set.finite_Iic (5+(4*E.a^3+27*E.b^2).natAbs)).eventually_cofinite_notMem)] with p hp
  change ¬ p.val ≤ _ at hp
  exact ⟨by omega,fun h => by have := Int.natAbs_le_of_dvd_ne_zero h E.disc; omega⟩

lemma slack_wact (E : Geo) (w g) : E.slack (wact w g) = E.slack w := by
  cases w <;> rfl

lemma WFinite.log_slack (E : Geo) : WFinite (fun w => log (E.slack w)) := by
  refine ⟨⟨⊥, inferInstance, over_iff.mpr fun w g _ => congrArg log (slack_wact ..)⟩, ?_⟩
  filter_upwards [cofinite_good E] with p hp e
  rw [E.slack_good e hp,log_one]

variable {E : Geo} {P Q : Pt}

lemma cofinite_green (h : P ∈ Algebraic E) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, green E (.fin e) P = 1 := by
  filter_upwards [cofinite_good E, cofinite_v_le_one (mem_defined.mp h).1] with p hp h' e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := green E (World.fin e) P
   let q3 := Tropic.Step.one Mist.kit
   let q4 := Tropic.Op.sub Mist.kit (log q2) (log q3)
   let q5 := Tropic.Op.pow Mist.kit q2 2
   let q6 := DFunLike.coe (World.v (World.fin e)) (Theta.x E.T P)
   let q7 := Tropic.Op.sup Mist.kit q3 q6
   let q8 := log q7
   let q9 := Tropic.Op.mul Mist.kit q5 q7
   let q10 := log q9
   let q11 := Geo.slack E (World.fin e)
   let q12 := Tropic.Op.mul Mist.kit q11 q9
   let q13 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => log q3) (Tropic.fork Mist.kit 2 (fun h => log q2) fun h =>
                                            log q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit q8 (log q3)) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (log q5) q8)
                                            (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q5) q8) q10) fun h => q10)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => log q11) fun h => Tropic.Op.add Mist.kit (log q11) q10) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q11) q10) (log q12)) fun h => log q12)) (Tropic.fork Mist.kit 14
     (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (log q3) (log q12)) fun h => Tropic.Op.sub Mist.kit q8 (log q6)) (Tropic.fork Mist.kit 15 (fun h => log q6) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (log q6)
     (log q3)) fun h => Tropic.Op.sub Mist.kit q10 (log q11))))) }
   have q14 := Tropic.spot_intro Mist.kit q13 1 (log q3) 43 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit q13 2 (log q2) 43 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q4 43 rfl rfl) _ _ q14 _ _ q15 (Tropic.Op.subRow Mist.kit (log q2) (log q3))
   have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q13 _ _ (@Tropic.spot_intro _ q13 3 _ 43 rfl rfl) _ _ q15 1 2 (@Mist.Rule.log_pow q2 2))
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q16 2) _ q17
   have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 4 _ 43 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 5 q8 43 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (log q3))
   have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 3 _ 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 5 q8 43 rfl rfl) _ _ (@Tropic.spot_intro _ q13 6 _ 43 rfl rfl) rfl
   have q21 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q22 := Tropic.spot_intro Mist.kit q13 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q5) q8) q10) 43 rfl rfl
   have q23 := Tropic.spot_intro Mist.kit q13 6 (Tropic.Op.add Mist.kit (log q5) q8) 43 rfl rfl
   have q24 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (log q5) q8) q10
   have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro Mist.kit q13 8 q10 43 rfl rfl) _ _ q23 q24
   have q26 := Tropic.spot_intro Mist.kit q13 9 (log q11) 43 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q13 8 q10 43 rfl rfl) _ _ (@Tropic.spot_intro _ q13 10 _ 43 rfl rfl) rfl
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q27
   have q29 := Tropic.Lin.req _ _ _ _ q26 _ _ q14 (Mist.Rule.eq_log _ q3 (Geo.slack_good _ e hp))
   have q30 := Tropic.spot_intro Mist.kit q13 13 (Tropic.Op.sub Mist.kit (log q3) (log q12)) 43 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q13 12 (log q12) 43 rfl rfl
   have q32 := Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q14 (Tropic.Op.subRow Mist.kit (log q3) (log q12))
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzNeg _ _ _ q29)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 11 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q13 12 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q13 10 _ 43 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q34)
   have q36 := Tropic.Step.of_zero Mist.kit (log q3) true log_one
   have q37 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q36) 3
   have q39 := Tropic.spot_intro Mist.kit q13 14 (Tropic.Op.sub Mist.kit q8 (log q6)) 43 rfl rfl
   have q40 := Tropic.spot_intro Mist.kit q13 15 (log q6) 43 rfl rfl
   have q41 := Tropic.Lin.radd _ _ _ _ q39 _ _ q40 _ _ (Tropic.spot_intro Mist.kit q13 5 q8 43 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (log q6))
   have q42 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q25)
   have q43 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42)
   have q44 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 11 _ 43 rfl rfl) _ _ q31 _ _ (@Tropic.spot_intro _ q13 10 _ 43 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q45 := Tropic.spot_intro Mist.kit q13 16 (Tropic.Op.sub Mist.kit (log q6) (log q3)) 43 rfl rfl
   have q46 := Tropic.Lin.radd _ _ _ _ q45 _ _ q14 _ _ q40 (Tropic.Op.subRow Mist.kit (log q6) (log q3))
   have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q46
   have q48 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q47)
   have q49 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q48)
   have q54 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   have q57 := fun (q53 : Tropic.Good Mist.kit false false q5) => have q55 := (Tropic.Step.of_zero Mist.kit q2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q2 q5 1 rfl) q53) :);
     (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q54 (green_pos E (World.fin e) P) q55 :)
   have q60 := fun (q58 : Tropic.Good Mist.kit false false q7) => Mist.Rule.bridge_np q7 q3 false (Tropic.Op.maxX Mist.kit q3 q6) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero _ _ true q58)
   have q61 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q57 q60)
   have q62 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q5) q8) q10) false q61
   have q64 := Mist.Rule.bridge_nn q7 q6 false (Tropic.Op.maxY Mist.kit q3 q6) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q65 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q2 q5 1 rfl) q64
   have q68 := fun (q63 : Tropic.Good Mist.kit false false q11) => have q66 := (Mist.Rule.bridge_nn q9 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q11) (@And.left _ _ (@green_xy E _ P))) (Tropic.Step.of_zero Mist.kit q11 true q63) :);
     (Tropic.Step.prod_nz _ _ _ _ rfl q57 q60 (Tropic.Step.sign_zero _ _ q65 q66) :)
   have q69 := Tropic.Step.prod_nz Mist.kit q11 q9 q12 (@Eq.refl ℝ q12) q68 (Tropic.Step.prod_nz _ _ _ _ rfl q57 q60)
   have q70 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q11) q10) (log q12)) false (Mist.Rule.log_mul _ _ _ rfl q69)
   have q71 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q13 11 _ 43 rfl rfl) q70
   have q72 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 q62) (Tropic.Pack.spot (Nat.pow 43 11)) q71
   have q73 := Mist.Rule.bridge_lr q3 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q12) (@And.right _ _ (@green_xy E _ P))) (Tropic.Step.pos_one Mist.kit)
   have q74 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (h' e)
   let q83 := Tropic.Op.sub Mist.kit q2 q3
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q13 _ (@Tropic.Lin.rzNeg _ q13 _ q16) 2) _ (@Tropic.Lin.rzPlus _ q13 _ (@Tropic.Lin.rscale _ q13 _ _ (@Tropic.spot_intro _ q13 3 _ 43 rfl rfl) _ _ q15 1 2
     (@Mist.Rule.log_pow q2 2)) _ (@Tropic.Lin.rzNeg _ q13 _ q19))
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ q20) _ q25
   have q88 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 17 _ 43 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro Mist.kit q13 8 q10 43 rfl rfl) (Tropic.Op.subRow Mist.kit q10 (log q11))
   have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (Tropic.Lin.rzNeg _ _ _ q29)
   have q90 := Tropic.Lin.rzPlus _ _ _ q86 _ (Tropic.Lin.rzPlus _ _ _ q87 _ q89)
   have q91 := Tropic.Step.of_zero Mist.kit (log q3) false log_one
   have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q91) 2
   have q93 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q90) _ q92
   have q96 := fun (q94 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz _ _ _ _ rfl q57 q60 (Tropic.Step.sign_zero _ _ q65 q94)
   have q97 := Mist.Rule.bridge_lr q9 q11 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q9 q11) (@And.left _ _ (@green_xy E _ P))) q96
   have q98 := Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q13 17 _ 43 rfl rfl) q97
   have q99 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (log q5) q8) q10) true q61
   have q100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 q99) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) q98
   have q101 := Mist.Rule.bridge_l q7 q3 false (Tropic.Op.maxX Mist.kit q3 q6) (Tropic.Step.pos_one Mist.kit)
   have q102 := Tropic.Lin.ofGood _ _ true q4 false _ _ (@Tropic.spot_intro _ q13 4 _ 43 rfl rfl) q101
   have q103 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 4)) q102 _ q100
   have q105 := fun (q85 : ¬Tropic.Good Mist.kit true true q4) => Tropic.Lin.finish Mist.kit q13 true q4 true (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.spot_intro Mist.kit q13 0 q4 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) 2)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17)))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q103) 1 (@Tropic.checked _ q13 _ 43 rfl rfl) q85
   have q107 := fun (q84 : ¬Tropic.Good Mist.kit true true q83) => Mist.Rule.bridge_s _ _ false q84 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q105)
   have q119 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 11)) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q30 q73)
   have q120 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 q62) _ q119
   have q122 := fun (q1 : ¬q2 = 1) => have q110 := (fun (q82 : Tropic.Good Mist.kit true false q83) => have q108 := (Tropic.Step.sign_zero _ _ q82 (Classical.byContradiction q107) :); have q109 := (@Iff.mpr (q2 = 1)
     (Tropic.Good Mist.kit false false q83) (Tropic.Op.eqSub Mist.kit q2 q3) q108 :); (q1 q109 :) :); have q111 := (Mist.Rule.bridge_sr q2 q3 false q110 (@Iff.mp _ _ q54 (green_pos E (World.fin e) P)) :); have q113 := (fun
     (q38 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q3)) => have q50 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q38) :); have q51 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8
     (log q6)) true q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q39 q51) :); have q76 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp _ _ _ q38) :); have q78 := (fun (q75 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_np q7 q3 false (Tropic.Op.maxX Mist.kit q3 q6) (Tropic.Step.pos_one Mist.kit) (Mist.Rule.bridge_nn q7 q6 true q76 q75) :);
     have q79 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q45 (Mist.Rule.bridge_lr q6 q3 false q74 q78) :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))
     (Tropic.Lin.ofGood _ _ true q4 true _ _ q30 q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q80) :);
     (Tropic.Lin.finish Mist.kit q13 true q4 false (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.spot_intro Mist.kit q13 0 q4 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 43 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot
     (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) 3)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))))) q81 1 (@Tropic.checked _ q13 _ 43 rfl rfl) q111 :) :); have q114 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q113) :); have q115 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q8 (log q3)) true q114 :); have q116 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q13 4 _ 43 rfl rfl) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 4))) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q35) _ q117 :);
     (Tropic.Lin.finish Mist.kit q13 true q4 false (Tropic.Pack.spot (Nat.pow 43 0)) (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 43 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot
        (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot
        (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))))))) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 43 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))))) (Tropic.Lin.plus _ _ _ _ _ q118 _ q120) 1 (@Tropic.checked _ q13 _ 43 rfl rfl) q111 :)
   exact Classical.byContradiction q122)

lemma WFinite.log_green (h : P ∈ Algebraic E) :
    WFinite (fun w => log (green E w P)) := by
  obtain ⟨K,_,hK⟩ := exists_defined h
  refine ⟨⟨K, inferInstance, fun _ _ h => congrArg log (over_green hK h)⟩, ?_⟩
  filter_upwards [cofinite_green h] with p hp e
  rw [hp e, log_one]

lemma height_parallelogram (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P+Q) + height E (P-Q) = 2 * (height E P + height E Q) := by
  unfold height
  have h := asum_congr (fun w => log_green_chord E w P Q)
  rw [asum_add,asum_add,asum_const_mul,asum_add,asum_log_v (chord_mem E hp hq)] at h
  linarith

lemma quadratic_height (E : Geo) : Quadratic (fun P : Algebraic E => height E P) :=
  fun x y => height_parallelogram x.property y.property

lemma height_nonneg (hp : P ∈ Algebraic E) : 0 ≤ height E P := by
  have hq : Quadratic (fun P : Algebraic E => -height E P) :=
    fun x y => by linarith [quadratic_height E x y]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (fun x => by
    rw [height, neg_neg]
    exact asum_mono (.log_green x.property) (.log_slack E) fun _ =>
      log_le_log (green_pos ..) (green_le ..)) ⟨P,hp⟩

@[simp] lemma height_zero (E : Geo) : height E 0 = 0 := (quadratic_height E).zero

@[simp] lemma height_neg (E : Geo) (P) : height E (-P) = height E P := by
  simp [height]

lemma height_nsmul (n : ℕ) (hp : P ∈ Algebraic E) :
    height E (n • P) = n ^ 2 * height E P :=
  (quadratic_height E).nsmul n ⟨P,hp⟩

lemma height_zsmul (n : ℤ) (hp : P ∈ Algebraic E) :
    height E (n • P) = n ^ 2 * height E P :=
  (quadratic_height E).zsmul n ⟨P,hp⟩

lemma height_auto (g : AutC) (hp : P ∈ Algebraic E) :
    height E (E.auto g P) = height E P := by
  unfold height
  simp_rw [← green_wact]
  rw [asum_wact (.log_green hp) g]

lemma algebraic_of_tors (E : Geo) (hp : IsOfFinAddOrder P) : P ∈ Algebraic E := by
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hp
  have : NeZero n := ⟨hn.ne'⟩
  exact grid_algebraic E n h

lemma height_add_grid {n} [NeZero n] (hp : P ∈ Algebraic E) (hq : Q ∈ grid n) :
    height E (P+Q) = height E P := by
  have := Nat.pos_of_neZero n
  apply mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by positivity)
  rw [← height_nsmul n ((Algebraic E).add_mem hp (grid_algebraic E n hq)),
    ← height_nsmul n hp, smul_add, mem_grid.mp hq, add_zero]

lemma height_add_tors (hp : P ∈ Algebraic E) (hq : IsOfFinAddOrder Q) :
    height E (P+Q) = height E P := by
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hq
  have : NeZero n := ⟨hn.ne'⟩
  exact height_add_grid hp (mem_grid.mpr h)

lemma height_grid (E : Geo) {n} [NeZero n] (hp : P ∈ grid n) :
    height E P = 0 := by simpa using height_add_grid (Algebraic E).zero_mem hp

lemma height_tors (E : Geo) (hp : IsOfFinAddOrder P) :
    height E P = 0 := by simpa using height_add_tors (Algebraic E).zero_mem hp

lemma quadratic_cauchy {A : Type*} [AddCommGroup A] {f : A → ℝ}
    (h : Quadratic f) (hn : ∀ x, 0 ≤ f x) (x y) :
    h.diff x y ^ 2 ≤ 4 * f x * f y := by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro z
  refine Rat.denseRange_cast.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro q
  have eq := h.diff_apply (q.num • x) (q.den • y)
  rw [map_nsmul,h.symm,map_zsmul,h.symm y x,h.zsmul,h.nsmul,zsmul_eq_mul,nsmul_eq_mul] at eq
  rw [Rat.cast_def]
  have := q.den_pos
  field_simp
  linarith [hn (q.num • x + q.den • y)]

lemma sqrt_height_add (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    √(height E (P+Q)) ≤ √(height E P) + √(height E Q) := by
  have h : height E (P+Q) - height E P - height E Q ≤
      2 * √(height E P) * √(height E Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (height_nonneg hp),sq_sqrt (height_nonneg hq),show (2:ℝ)^2=4 by norm_num]
    exact quadratic_cauchy (quadratic_height E) (fun x => height_nonneg x.property) ⟨P,hp⟩ ⟨Q,hq⟩
  rw [sqrt_le_iff]
  constructor
  · positivity
  · rw [add_sq,sq_sqrt (height_nonneg hp),sq_sqrt (height_nonneg hq)]
    linarith

lemma height_add_le (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P+Q) ≤ 2 * (height E P + height E Q) := by
  linarith [height_parallelogram hp hq,height_nonneg ((Algebraic E).sub_mem hp hq)]

lemma sqrt_height_sub (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    √(height E (P-Q)) ≤ √(height E P) + √(height E Q) := by
  simpa [sub_eq_add_neg] using sqrt_height_add hp ((Algebraic E).neg_mem hq)

lemma height_sub_le (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P-Q) ≤ 2 * (height E P + height E Q) := by
  simpa [sub_eq_add_neg] using height_add_le hp ((Algebraic E).neg_mem hq)

lemma sqrt_height_sum {ι : Type*} {f : ι → Pt} {s : Finset ι}
    (h : ∀ i ∈ s, f i ∈ Algebraic E) :
    √(height E (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, √(height E (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h1,h2⟩ := h
    exact (sqrt_height_add h1 ((Algebraic E).sum_mem h2)).trans (by gcongr; exact ih h2)

lemma height_sum_le {ι : Type*} {f : ι → Pt} {s : Finset ι}
    (h : ∀ i ∈ s, f i ∈ Algebraic E) :
    height E (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, height E (f i) := by
  rw [← sq_sqrt (height_nonneg ((Algebraic E).sum_mem h))]
  refine (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_height_sum h) 2).trans ?_
  have eq : ∑ i ∈ s, √(height E (f i))^2 = ∑ i ∈ s, height E (f i) :=
    Finset.sum_congr rfl (fun i hi => sq_sqrt (height_nonneg (h i hi)))
  simpa [eq] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
    (fun i => √(height E (f i)))

end OAI.NumberTheory.ShaFiniteness
