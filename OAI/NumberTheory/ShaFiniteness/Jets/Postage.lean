-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Forward
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferBound
public import OAI.NumberTheory.ShaFiniteness.Jets.Paid

/-!
## Sharp and coarse heights of a term

The sharp bound is for the center operator and uses the height of
the site (in particular the dependence is quadratic in grid level
with a coefficient proportional to that height). The coarse bound
for the path is also linear in jet lengths, but has constants which
could depend arbitrarily on the path and site.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Real Classical

def allowanceBase (E : Geo) (d : ℕ) (P : Pt) :=
  3 * asum (fun w => log (E.slack w)) + 2 * log d + (d:ℝ)^2 * height E P

namespace Fixture.Site

variable {E : Geo} {K : Amb} [NumberField K] [IsGalois ℚ K]
  {u : Param} {A : Arena E u K} {d j : ℕ} [NeZero d] {F : Fixture A d}
  {P : Pt} (hp : F.Site P) (hj : Dyad j)

include hp

set_option maxHeartbeats 4000000 in
lemma fees :
    ∃ f, WFinite f ∧ asum f = allowanceBase E d P ∧
      ∀ w, (F.packet hj).Budget w P (exp (f w)) := by
  have ha := (F.packet hj).nonzero
  let α := (F.packet hj).α
  have ht : IsOfFinAddOrder α := F.tors.nsmul
  have hz := Defined.algebraic K hp.point
  have hd : (d:ℂ) ∈ alg := natCast_mem _ _
  have hf := (WFinite.log_slack E).const_mul 3
  have h' := WFinite.log_green (add_mem (Defined.algebraic K F.mem) (nsmul_mem hz d))
  refine ⟨_, ((((hf.add ((WFinite.winf (log d)).const_mul 2)).sub
    (WFinite.log_v hd)).sub (WFinite.log_green (algebraic_of_tors E ht))).sub h'), ?_, ?_⟩
  · rw [asum_sub,asum_sub,asum_sub,asum_add,asum_const_mul,asum_const_mul,asum_winf,
      asum_log_v hd,sub_zero,sub_eq_add_neg _ (asum _), ← height,
      sub_eq_add_neg, ← height, height_tors E ht, add_zero, add_comm F.b,
      height_add_tors (nsmul_mem hz d) F.tors,height_nsmul _ hz]
    rfl
  intro w
  have ae : α ≠ 0 := ha
  have pe := hp.avoids.ne
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have loss : exp (winf (log d) w) = w.loss d := by
    cases w
    · exact exp_log (by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := RankCircuits.Tropic.Op.ltNot ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) (((RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) : RankCircuits.Mist.kit.K) :) (((Nat.cast d) : ℝ) :)
                         have q7 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast d))) => have q5 := (fun (q2 : Not (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (@Nat.cast Real instNatCast d))) => have q4 := (@Iff.mpr (@LT.lt ℝ _ 0
                           (Nat.cast d)) (Not (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (@Nat.cast Real instNatCast d))) q3 q2 :); (q1 q4 :) :); have q6 := (RankCircuits.Mist.Rule.bridge_nn
                           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Nat.cast d) true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) d1) (byContradiction q5) :); (RankCircuits.Tropic.Step.pos_one _ q6 :)
                         exact byContradiction q7))
    · exact exp_zero
  have le : w.v d ≤ w.loss d := by
    cases w
    · simp [World.inf_nat]
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       let q2 := DFunLike.coe (World.v (World.fin qi2)) (Nat.cast d)
       let q3 := World.loss (World.fin qi2) (Nat.cast d)
       have q4 := @World.loss_ultra _ (@World.instUltraComplexVFin qi1 qi2) (Nat.cast d)
       let q5 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
       let q6 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q3)
       have q7 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 11, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => q6) fun h => log q3)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
         RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q5)) fun h => log q5)) }) 1 (log q3) 11 rfl rfl
       have q8 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 11, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => q6) fun h => log q3)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
         RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q5)) fun h => log q5)) }) 4 (log q5) 11 rfl rfl
       have q9 := RankCircuits.Tropic.Lin.req _ _ _ _ q7 _ _ q8 (RankCircuits.Mist.Rule.eq_log _ q5 q4)
       have q10 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log q5)
       have q11 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 3 _ 11 rfl rfl) _ _ q8 _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 11 rfl rfl) q10
       have q12 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log q3)
       have q13 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 q6 11 rfl rfl) _ _ q7 _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 11 rfl rfl) q12
       have q14 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q13) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q11 _ q9)
       have q16 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q3
       have q20 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q5
       have q21 := @RankCircuits.Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin qi1 qi2) d
       have q22 := @Iff.mp (DFunLike.coe (World.v (World.fin qi2)) (Nat.cast d) ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q5)) q20 q21
       have q23 := @RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v (World.fin qi2)) (Nat.cast d)
       have q25 := fun (q19 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q5) => RankCircuits.Mist.Rule.bridge_np q2 q5 true q22 q19 (And.left q23)
       have q26 := @Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q5) (RankCircuits.Mist.Rule.eq_sign _ q5 false q4) (byContradiction q25)
       have q29 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 11, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => q6) fun h => log q3)
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
         RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q5)) fun h => log q5)) }) 3 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q5)) 11 rfl rfl
       have q38 := fun (q1 : ¬q2 ≤ q3) => have q18 := (fun (q15 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q3)) => have q17 := (@Iff.mpr _
         (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q3)) q16 q15 :); (q1 q17 :) :); have q27 := (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q18 q26 :);
         have q28 := (RankCircuits.Mist.Rule.bridge_lr q2 q5 false q22 q27 :); have q30 := (RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q29 q28 :); have q31 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _
         (RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ q14) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 3))) q30 :); have q35 := (fun (q32 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q3) =>
         have q33 := (RankCircuits.Mist.Rule.bridge_nn q2 q5 true q22 (@Iff.mp _ _ (@RankCircuits.Mist.Rule.eq_sign q3 q5 _ q4) q32) :); (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q18 q26 q33 :) :);
         have q36 := (RankCircuits.Mist.Rule.bridge_s q2 q3 false q18 q35 :);
         (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 11, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => q6) fun h => log q3)
                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q5)) fun h => log q5)) }) true q6 true (RankCircuits.Tropic.Pack.spot (Nat.pow 11 0)) (@RankCircuits.Tropic.spot_intro _ _ 0 _ 11 rfl rfl)
            (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 11 0))
            (RankCircuits.Tropic.Pack.spot (Nat.pow 11 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 2))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
            (RankCircuits.Tropic.Pack.spot (Nat.pow 11 3)) (RankCircuits.Tropic.Pack.spot (Nat.pow 11 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 2)))) (RankCircuits.Tropic.Pack.plus
            (RankCircuits.Tropic.Pack.spot (Nat.pow 11 1)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 4)))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 11 3)))) q31 0
            (@RankCircuits.Tropic.checked _ _ _ 11 rfl rfl) q36 :)
       exact byContradiction q38)
  rw [exp_sub,exp_sub,exp_sub,exp_add,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, exp_nat_mul,exp_nat_mul,loss,
    exp_log (by (set_option backward.isDefEq.respectTransparency false in
                 have q3 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (Geo.slack E w)
                 have q7 := fun (q1 : ¬0 < Geo.slack E w) => have q5 := (fun (q2 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (Geo.slack E w)) => have q4 := (@Iff.mpr (0 < Geo.slack E w)
                   (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (Geo.slack E w)) q3 q2 :); (q1 q4 :) :); have q6 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Geo.slack E w) true
                   (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) (@And.left _ _ (@Geo.slack_basic E w))) (byContradiction q5) :); (RankCircuits.Tropic.Step.pos_one _ q6 :)
                 exact byContradiction q7)),exp_log (w.v.pos (NeZero.ne (d:ℂ))),
    green,if_neg ae,exp_log (E.delta_pos w ae),
    green,if_neg pe,exp_log (E.delta_pos w pe)]
  constructor
  case' site => change 1 ≤ E.rho w (F.b + d • P) * _
  all_goals (first
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3
                let q2 := Model.rho E.toModel w (F.b + d • P)
                let q3 := Geo.slack E w
                let q4 := World.loss w (Nat.cast d)
                let q5 := DFunLike.coe (World.v w) (Nat.cast d)
                let q6 := E.delta w α
                let q7 := E.delta w (F.b + d • P)
                let q8 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 3
                let q9 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q4 2
                let q10 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q8 q9
                let q11 := log q10
                let q12 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q10 q5
                let q13 := log q12
                let q14 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q6
                let q15 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q12 q6
                let q16 := log q15
                let q17 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q7
                let q18 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q15 q7
                let q19 := log q18
                let q20 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q18
                let q21 := log q20
                let q22 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                let q23 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q22) q21
                let q24 := Model.rho E.toModel w α
                let q25 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q24
                let q26 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q6
                let q27 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q2
                let q28 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 217, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                   (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log q3) fun h => log q9)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                   (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) fun h =>
                                                                                   RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => q11)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5)) fun h => log q5))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log
                                                                                   (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13))))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                                                                   (fun h => q13) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q14) fun h => log q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15
                                                                                   (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                                                   RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) fun h => q16)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q17)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q7) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q19) fun h => log q2)))))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21) fun h => q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (fun h => q23)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => log q22) fun h => log q24))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q24)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q24)) (log q25)) fun h => log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6)
                  (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q6)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q6)) (log q26))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 41 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q26) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q24) (log q26)) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q2)) (log q27)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q27) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7)
                  (log q27)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 44 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 42 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q22) (log (Nat.cast d)))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 43 (fun h => log (Nat.cast d)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q4))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 45 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log (Nat.cast d))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 46 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q24) (log q22)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q22)))))) }
                have q29 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 0 (log q8) 217 rfl rfl
                have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 2 (log q9) 217 rfl rfl
                have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 4 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) 217 rfl rfl
                have q32 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9))
                have q33 := RankCircuits.Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q31 q32
                have q34 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q33) 2
                have q35 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 3 _ 217 rfl rfl) 1 2 (@RankCircuits.Mist.Rule.log_pow q4 2)) 2) _ q34
                have q36 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 1 _ 217 rfl rfl) 1 3 (@RankCircuits.Mist.Rule.log_pow q3 3)) 2) _ q35
                have q37 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 6 q11 217 rfl rfl
                have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 5 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11) 217 rfl rfl
                have q39 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11
                have q40 := RankCircuits.Tropic.Lin.radd _ _ _ _ q38 _ _ q37 _ _ q31 q39
                have q41 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 7 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 8 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 9 _ 217 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q5)) 2
                have q42 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q40 2) _ q41
                have q43 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 q11 _ q37 _ _ (@RankCircuits.Tropic.spot_intro _ q28 7 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 10 _ 217 rfl rfl) rfl)) 2
                have q44 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 12 q13 217 rfl rfl
                have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log
                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13) 217 rfl rfl
                have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 10 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) 217 rfl rfl
                have q47 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13
                have q48 := RankCircuits.Tropic.Lin.radd _ _ _ _ q45 _ _ q44 _ _ q46 q47
                have q49 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q48 2)
                have q50 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q42 _ q49)
                have q51 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 q13 _ q44 _ _ (@RankCircuits.Tropic.spot_intro _ q28 13 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 15 _ 217 rfl rfl) rfl)) 2
                have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 17 q16 217 rfl rfl
                have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) 217 rfl rfl
                have q54 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 15 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) 217 rfl rfl
                have q55 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16
                have q56 := RankCircuits.Tropic.Lin.radd _ _ _ _ q53 _ _ q52 _ _ q54 q55
                have q57 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q56 2)
                have q58 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 13 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 14 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 9 _ 217 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q6)) 2) _ q57
                have q59 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 q16 _ q52 _ _ (@RankCircuits.Tropic.spot_intro _ q28 18 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 20 _ 217 rfl rfl) rfl)) 2
                have q60 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 18 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 19 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 9 _ 217 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q7)) 2) _ q59
                have q61 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 23 _ 217 rfl rfl) q19 _
                  (@RankCircuits.Tropic.spot_intro _ q28 22 q19 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 24 _ 217 rfl rfl) rfl)) 2
                have q62 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 22 q19 217 rfl rfl
                have q63 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) 217 rfl rfl
                have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 20 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) 217 rfl rfl
                have q65 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19
                have q66 := RankCircuits.Tropic.Lin.radd _ _ _ _ q63 _ _ q62 _ _ q64 q65
                have q67 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q66 2) _ q61
                have q68 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q58 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q60 _ q67)
                have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 27 q23 217 rfl rfl
                have q70 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 26 q21 217 rfl rfl
                have q71 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 28 (log q22) 217 rfl rfl
                have q72 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q22) q21
                have q73 := RankCircuits.Tropic.Lin.radd _ _ _ _ q69 _ _ q70 _ _ q71 q72
                have q74 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q73) 2
                have q75 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q74 _ (@RankCircuits.Tropic.Lin.rzTimes _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 1 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 29 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 30 _ 217 rfl rfl) rfl) 3)
                have q76 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 25 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21) 217 rfl rfl
                have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 24 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) 217 rfl rfl
                have q78 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21
                have q79 := RankCircuits.Tropic.Lin.radd _ _ _ _ q76 _ _ q70 _ _ q77 q78
                have q80 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q79 2) _ q75
                have q81 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 31 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 32 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 30 _ 217 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 3
                have q82 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 14 (log q6) 217 rfl rfl
                have q83 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 33 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q25)) 217 rfl rfl
                have q84 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 32 (log q25) 217 rfl rfl
                have q85 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log q25)
                have q86 := RankCircuits.Tropic.Lin.radd _ _ _ _ q83 _ _ q84 _ _ q82 q85
                have q87 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q81 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q86 3)
                have q88 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 1 _ 217 rfl rfl) _ _ q82 _ _ (@RankCircuits.Tropic.spot_intro _ q28 34 _ 217 rfl rfl) rfl) _
                  (@RankCircuits.Tropic.Lin.rzNeg _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 35 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 36 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 34 _ 217 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _)))
                have q89 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q80 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q87 _ q88)
                have q90 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 29 (log q24) 217 rfl rfl
                have q91 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 37 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q24) (log q26)) 217 rfl rfl
                have q92 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 36 (log q26) 217 rfl rfl
                have q93 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q24) (log q26)
                have q94 := RankCircuits.Tropic.Lin.radd _ _ _ _ q91 _ _ q92 _ _ q90 q93
                have q95 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 1 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 23 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 38 _ 217 rfl rfl) rfl) 2
                have q96 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q28 _ (@RankCircuits.Tropic.Lin.radd _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q28 39 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 40 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q28 38 _ 217 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 2
                have q97 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 41 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q27)) 217 rfl rfl
                have q98 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 40 (log q27) 217 rfl rfl
                have q99 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 19 (log q7) 217 rfl rfl
                have q100 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q7) (log q27)
                have q101 := RankCircuits.Tropic.Lin.radd _ _ _ _ q97 _ _ q98 _ _ q99 q100
                have q102 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q96 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q101 2)
                have q103 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q94 _ q95) _ q102
                have q104 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 43 (log (Nat.cast d)) 217 rfl rfl
                have q105 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q22) (log (Nat.cast d))
                have q106 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 42 _ 217 rfl rfl) _ _ q104 _ _ q71 q105
                have q107 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 3 (log q4) 217 rfl rfl
                have q108 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 8 (log q5) 217 rfl rfl
                have q109 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q5) (log q4)
                have q110 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 44 _ 217 rfl rfl) _ _ q107 _ _ q108 q109
                have q111 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q106 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q110 2)
                have q112 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log (Nat.cast d))
                have q113 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 45 _ 217 rfl rfl) _ _ q104 _ _ q107 q112
                have q114 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q113) 2
                have q115 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q24) (log q22)
                have q116 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 46 _ 217 rfl rfl) _ _ q71 _ _ q90 q115
                have q117 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q114 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q116 2)
                have q118 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q103 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q111 _ q117)
                have q119 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q68) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q89 _ q118)
                have q120 := RankCircuits.Tropic.Lin.ofZero _ _ true q23 _ q119
                have q121 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 9 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 217 rfl rfl
                have q122 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                have q123 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q121 (RankCircuits.Tropic.Step.of_zero _ _ false q122)
                have q124 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)) q123 6
                have q125 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q120 _ q124
                have q127 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q7
                let q130 := Model.rho E.toModel w P
                have q131 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q130 q22
                have q132 := @Iff.mp (q130 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q130 q22)) q131 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                have q134 := fun (q129 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q22) => RankCircuits.Mist.Rule.bridge_np q130 q22 true q132 q129 (@And.left _ _ (@Model.rho_basic _ w P))
                have q135 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q22 q3
                have q136 := @Iff.mp (1 ≤ q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q3)) q135 (And.left (Geo.slack_basic E w))
                have q138 := fun (q128 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) => RankCircuits.Mist.Rule.bridge_np q22 q3 true q136 q128 (byContradiction q134)
                have q139 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q7 q17 rfl true false
                have q141 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q7 q17 rfl true true
                have q144 := fun (q140 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q17) => have q142 := (Iff.mp q141 (RankCircuits.Tropic.Step.sign_cover _ _ q140) :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q127 (Geo.delta_pos E w pe) q142 :)
                let q145 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q7
                have q146 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q8 1 rfl true
                have q149 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q145
                have q150 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q145)) q149 (@And.right _ _ (@Geo.delta_compare E w _))
                have q153 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q7 q27
                have q154 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q27)) q153 (@And.left _ _ (@Geo.delta_compare E w _))
                have q157 := fun (q126 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) => have q147 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q8 true q126 :);
                  have q148 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q145 (@Eq.refl ℝ q145) _ _ (Iff.mp q146 q147) (Iff.mp q139 (byContradiction q144)) :); have q151 := (RankCircuits.Mist.Rule.bridge_nn q2 q145 true q150 q148 :);
                  have q152 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q2 q27 (@Eq.refl ℝ q27) false true (byContradiction q138) q151 :); have q155 := (RankCircuits.Mist.Rule.bridge_nn q7 q27 true q154 q152 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q127 (Geo.delta_pos E w pe) q155 :)
                have q159 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q5
                have q160 := @NeZero.ne _ _ _ (@NeZero.charZero _ _ qi3 _ Complex.instCharZero)
                have q161 := @AbsoluteValue.pos _ ℝ _ semiring partialOrder (World.v w) _ q160
                have q162 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q4 q9 1 rfl
                have q165 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q4
                have q166 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q4)) q165 le
                have q169 := fun (q158 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => have q163 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) q162 q158 :); have q164 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q4 true q163 :);
                  have q167 := (RankCircuits.Mist.Rule.bridge_nn q5 q4 true q166 q164 :); (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q159 q161 q167 :)
                have q170 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) q157 q169
                have q171 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q170)
                have q172 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q38 q171
                have q173 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5))) q172 2
                have q174 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q10 q5
                have q176 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5) rfl true true
                have q179 := fun (q175 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5)) => have q177 := (Iff.mp q176 (RankCircuits.Tropic.Step.of_zero _ _ true q175) :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q159 q161 q177 :)
                have q180 := RankCircuits.Tropic.Step.prod_nz _ q10 _ q12 q174 q170 q179
                have q181 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log
                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13) true (RankCircuits.Mist.Rule.log_mul _ _ _ q174 q180)
                have q182 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q45 q181
                have q183 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11))) q182 2
                have q184 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q173 _ q183
                have q185 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q125 _ q184
                have q186 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q12 q6
                have q188 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q6
                have q189 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q14 rfl true true
                have q192 := fun (q187 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q14) => have q190 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true q187 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q188 (Geo.delta_pos E w ae) (Iff.mp q189 q190) :)
                have q193 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q12 q14 q15 q186 q180 q192
                have q194 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q186 q193)
                have q195 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q53 q194
                have q196 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16))) q195 2
                have q197 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q15 q7
                have q201 := fun (q198 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q17) => have q199 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q17 true q198 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q127 (Geo.delta_pos E w pe) (Iff.mp q141 q199) :)
                have q202 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q17 q18 q197 q193 q201
                have q203 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q197 q202)
                have q204 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q63 q203
                have q205 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 21))) q204 2
                have q206 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q196 _ q205
                have q212 := fun (q207 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q208 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q207 :);
                  have q209 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q27 rfl _ _ (byContradiction q138) q208 :); have q210 := (RankCircuits.Mist.Rule.bridge_nn q7 q27 true q154 q209 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q127 (Geo.delta_pos E w pe) q210 :)
                have q213 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q18 q20 rfl q212 q202
                have q214 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q213)
                have q215 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q76 q214
                have q216 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25))) q215 2
                have q217 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q22) true log_one
                have q218 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q71 q217
                have q219 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) q218 2
                have q221 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q8 2 rfl
                have q229 := fun (q220 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q222 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q221 q220 :); have q223 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q8 true q222 :);
                  have q224 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q145 rfl _ _ (Iff.mp q146 q223) (Iff.mp q139 (byContradiction q144)) :); have q225 := (RankCircuits.Mist.Rule.bridge_nn q2 q145 true q150 q224 :);
                  have q226 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q2 q27 (@Eq.refl ℝ q27) false true (byContradiction q138) q225 :); have q227 := (RankCircuits.Mist.Rule.bridge_nn q7 q27 true q154 q226 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q127 (Geo.delta_pos E w pe) q227 :)
                have q233 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q25
                have q234 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q25)) q233 (@And.left _ _ (@Geo.delta_compare E w _))
                have q237 := fun (q230 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q24) => have q231 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q24 true q230 :);
                  have q232 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (byContradiction q138) q231 :); have q235 := (RankCircuits.Mist.Rule.bridge_nn q6 q25 true q234 q232 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q188 (Geo.delta_pos E w ae) q235 :)
                have q238 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q24 q25 rfl q229 q237
                have q239 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q24)) (log q25)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q238)
                have q240 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 31 _ 217 rfl rfl) q239
                have q241 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 31)) q240 3
                have q242 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q219 _ q241
                have q243 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q216 _ q242
                have q244 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q206 _ q243
                have q245 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q185 _ q244
                have q246 := RankCircuits.Mist.Rule.bridge_lr q6 q25 false q234 (@Iff.mp _ _ q188 (Geo.delta_pos E w ae))
                have q247 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ q83 q246
                have q248 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33))) q247 3
                have q250 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q14 rfl false false
                have q253 := fun (q249 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6) => have q251 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true (Iff.mpr q250 q249) :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q188 (Geo.delta_pos E w ae) (Iff.mp q189 q251) :)
                have q254 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q6 q26 rfl q229 q253
                have q255 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q6)) (log q26)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q254)
                have q256 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 35 _ 217 rfl rfl) q255
                have q257 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q248 (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35)) q256
                have q262 := fun (q258 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q24) => have q259 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (byContradiction q138) q258 :);
                  have q260 := (RankCircuits.Mist.Rule.bridge_nn q6 q25 true q234 q259 :); (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q188 (Geo.delta_pos E w ae) q260 :)
                have q263 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q24 q26
                have q264 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q24 q26)) q263 (@And.right _ _ (@Geo.delta_compare E w _))
                have q265 := RankCircuits.Mist.Rule.bridge_lr q24 q26 false q264 q262
                have q266 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ q91 q265
                have q267 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q28 39 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q2)) (log q27)) 217 rfl rfl
                have q268 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q2 q27 rfl q229 q212
                have q269 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q2)) (log q27)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q268)
                have q270 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q267 q269
                have q271 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) q270 2
                have q272 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37))) q266 _ q271
                have q273 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q257 _ q272
                have q274 := RankCircuits.Mist.Rule.bridge_lr q7 q27 false q154 (@Iff.mp _ _ q127 (Geo.delta_pos E w pe))
                have q275 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ q97 q274
                have q276 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41))) q275 2
                have q278 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q22
                have q279 := @Iff.mp (q2 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q22)) q278 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                have q284 := fun (q277 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q22) => have q280 := (RankCircuits.Mist.Rule.bridge_nn q2 q22 true q279 q277 :);
                  have q281 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q2 q27 (@Eq.refl ℝ q27) false true (byContradiction q138) q280 :); have q282 := (RankCircuits.Mist.Rule.bridge_nn q7 q27 true q154 q281 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q127 (Geo.delta_pos E w pe) q282 :)
                have q285 := RankCircuits.Tropic.Op.leSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q22 : RankCircuits.Mist.kit.K) :) (((Nat.cast d) : ℝ) :)
                have q286 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast d)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 (@Nat.cast Real instNatCast d))) q285 d1
                have q287 := RankCircuits.Mist.Rule.bridge_lr q22 (Nat.cast d) false q286 q284
                have q288 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ (@RankCircuits.Tropic.spot_intro _ q28 42 _ 217 rfl rfl) q287
                have q289 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 42))) q288 2
                have q290 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q276 _ q289
                have q291 := RankCircuits.Mist.Rule.bridge_lr q5 q4 false q166 (@Iff.mp _ _ q159 q161)
                have q292 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ (@RankCircuits.Tropic.spot_intro _ q28 44 _ 217 rfl rfl) q291
                have q293 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44))) q292 2
                have q294 := RankCircuits.Tropic.Op.eqSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q4 : ℝ) :) (((Nat.cast d) : ℝ) :)
                have q296 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q22)
                have q297 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 47 _ 217 rfl rfl) _ _ q71 _ _ q107 q296
                have q298 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q297) 2
                have q299 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q298 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q116 2)
                have q300 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q28 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q101 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q110 2)) _ q299
                have q301 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q28 _ q94 _ (@RankCircuits.Tropic.Lin.rzPlus _ q28 _ q95 _ q96)) _ q300
                have q302 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q68) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q89 _ q301)
                have q303 := RankCircuits.Tropic.Lin.ofZero _ _ true q23 _ q302
                have q304 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q303 _ q124
                have q305 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q304 _ q184
                have q306 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q305 _ (@RankCircuits.Tropic.Lin.plus _ q28 _ q23 _ q206 _ (@RankCircuits.Tropic.Lin.plus _ q28 _ q23 _ q216 _ q219))
                have q307 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q271 _ q276
                have q308 := RankCircuits.Tropic.Op.eqSub RankCircuits.Mist.kit q4 q22
                have q314 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q24 q22
                have q315 := @Iff.mp (Model.rho E.toModel w (Packet.α (packet F hj)) ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q24 q22)) q314 (@And.left _ _
                  (@And.right _ _ (@Model.rho_basic _ w _)))
                have q316 := RankCircuits.Mist.Rule.bridge_lr q24 q22 false q315 q262
                have q317 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ (@RankCircuits.Tropic.spot_intro _ q28 46 _ 217 rfl rfl) q316
                have q318 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46))) q317 2
                have q322 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q241 _ q248
                have q323 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35)) q256 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37))) q266
                have q324 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q322 _ q323
                have q328 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q22 q20
                have q332 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q4 q9 1 rfl
                have q333 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (@Iff.mpr _ _ (@RankCircuits.Tropic.Step.pow_odd _ q3 q8 1 rfl _) (byContradiction q138)) q332
                have q334 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5) rfl true false
                have q335 := Iff.mpr q334 (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ _))
                have q336 := RankCircuits.Tropic.Step.prod_sign _ _ _ q12 q174 false _ q333 q335
                have q340 := fun (q337 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q14) => have q338 := (Iff.mp q189 (RankCircuits.Tropic.Step.sign_cover _ _ q337) :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q188 (Geo.delta_pos E w ae) q338 :)
                have q341 := RankCircuits.Tropic.Step.prod_sign _ _ _ q15 q186 false _ q336 (byContradiction q340)
                have q342 := RankCircuits.Tropic.Step.prod_sign _ _ _ q18 q197 false _ q341 (byContradiction q144)
                have q343 := And.left (Model.rho_basic E.toModel w (F.b + d • P))
                have q344 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q18 q20 (@Eq.refl ℝ q20) false false q343 q342
                have q346 := fun (q331 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q20) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q18 q20 rfl q212 q202 (RankCircuits.Tropic.Step.sign_zero _ _ q344 q331)
                have q360 := fun (q1 : (¬1 ≤ q2 * (q3 ^ 3 * q4 ^ 2 / q5 / q6 / q7) :)) => have q330 := (fun (q327 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q20)) =>
                  have q329 := (@Iff.mpr (1 ≤ q2 * (q3 ^ 3 * q4 ^ 2 / q5 / q6 / q7) :) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q20)) q328 q327 :); (q1 q329 :) :);
                  have q347 := (RankCircuits.Mist.Rule.bridge_s q22 q20 false q330 q346 :); have q349 := (fun (q295 : ¬(q4 = Nat.cast d ∧ ¬RankCircuits.Mist.Ultra (World.v w))) => have q309 := (And.left (@RankCircuits.Tropic.Op.orElim _ _
                  (@World.loss_cases w _) q295) :); have q310 := (@Iff.mp (q4 = 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q22)) q308 q309 :);
                  have q311 := (RankCircuits.Mist.Rule.bridge_l q4 q22 false (RankCircuits.Tropic.Step.of_zero _ _ false q310) q284 :); have q312 := (RankCircuits.Tropic.Lin.ofGood _ _ true q23 false _ _
                  (@RankCircuits.Tropic.spot_intro _ q28 47 _ 217 rfl rfl) q311 :); have q313 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 47)) q312 2 :);
                  have q319 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q313 _ q318 :); have q320 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q293 _ q319 :); have q321 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q307 _ q320 :);
                  have q325 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q324 _ q321 :); have q326 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q306 _ q325 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q28 true q23 true
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27)) q69 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) 3))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 3)) 2))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 0))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 6))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10)))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15))))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15)))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20))))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20)))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24))))) 2))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30)))) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 31)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30))))) 3)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 32)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14)))) 3)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34))))))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38)))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 19)))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 8)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 47)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29)))) 2))))))
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)) 6)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 5))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 21))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 31)) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33))) 3)) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41))) 2))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 47)) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46))) 2)))))) q326 1
                  (@RankCircuits.Tropic.checked _ q28 _ 217 rfl rfl) q347 :) :); have q350 := (@Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4
                  (@Nat.cast Real instNatCast d))) q294 (And.left (byContradiction q349)) :); have q351 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log
                  (Nat.cast d))) false (RankCircuits.Mist.Rule.bridge_eq _ _ q350) :); have q352 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@RankCircuits.Tropic.spot_intro _ q28 45 _ 217 rfl rfl) q351 :);
                  have q353 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 45)) q352 2 :); have q354 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q353 _ q318 :);
                  have q355 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q293 _ q354 :); have q356 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q290 _ q355 :); have q357 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q273 _ q356 :);
                  have q358 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q245 _ q357 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q28 true q23 true (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27))
                                                                                          (@RankCircuits.Tropic.spot_intro _ _ 27 _ 217 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 1)) 3))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 3)) 2))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4)))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2)) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10)))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15)))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 18)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17))
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20))))) 2))
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 22))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 22)))
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24))))) 2))))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26)))
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27))
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))))) 2)
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1))
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30)))) 3)))
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 31)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30))))) 3) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14)))) 3)) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)))))))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38))))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 19)))) 2))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 42)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 43))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 8)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 45)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 43))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29)))) 2)))))) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)) 6)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 11))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 21))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 25))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 28))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 31)) 3))))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33))) 3) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 39)) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 42))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 44))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 45)) 2)
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46))) 2)))))) q358 1
                                                                                          (@RankCircuits.Tropic.checked _ q28 _ 217 rfl rfl) q347 :)
                exact byContradiction q360)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3
                let q2 := Geo.slack E w
                let q3 := World.loss w (Nat.cast d)
                let q4 := DFunLike.coe (World.v w) (Nat.cast d)
                let q5 := E.delta w α
                let q6 := E.delta w (F.b + d • P)
                let q7 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 3
                let q8 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 2
                let q9 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q7 q8
                let q10 := log q9
                let q11 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q9 q4
                let q12 := log q11
                let q13 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5
                let q14 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q11 q5
                let q15 := log q14
                let q16 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q6
                let q17 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q14 q6
                let q18 := log q17
                let q19 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) q18
                let q20 := Model.rho E.toModel w α
                let q21 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q20
                let q22 := Model.rho E.toModel w (F.b + d • P)
                let q23 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q22
                let q24 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                let q25 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 95, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                   (fun h => log q7) fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                   (fun h => log q3) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                   (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                   RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                   (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h =>
                                                                                   RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                                                   RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h =>
                                                                                   RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20)
                  fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => log q22) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) (log q22)) (log q23)) fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6)
                  (log q23)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q24) (log (Nat.cast d))) fun h => log (Nat.cast d))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q3)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log (Nat.cast d)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q24)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q22) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q24)))))) }
                have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 2 (log q8) 95 rfl rfl
                have q27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 3 (log q3) 95 rfl rfl
                have q28 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q26 _ _ q27 _ _ (RankCircuits.Mist.Rule.log_pow q3 2)
                have q29 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q25 _ _ (@RankCircuits.Tropic.spot_intro _ q25 0 _ 95 rfl rfl) _ _ q26 _ _ (@RankCircuits.Tropic.spot_intro _ q25 4 _ 95 rfl rfl) rfl)
                have q30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 95 rfl rfl) 1 3
                  (@RankCircuits.Mist.Rule.log_pow q2 3)) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q28 _ q29)
                have q31 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q25 _ _ (@RankCircuits.Tropic.spot_intro _ q25 7 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 8 _ 95 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q25 9 _ 95 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q4)) _ (@RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@RankCircuits.Tropic.Lin.radd _ q25 q10 _
                  (@RankCircuits.Tropic.spot_intro _ q25 6 q10 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 7 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 10 _ 95 rfl rfl) rfl))
                have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 6 q10 95 rfl rfl
                have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 5 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) 95 rfl rfl
                have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 4 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) 95 rfl rfl
                have q35 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10
                have q36 := RankCircuits.Tropic.Lin.radd _ _ _ _ q33 _ _ q32 _ _ q34 q35
                have q37 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q31)
                have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 13 (log q13) 95 rfl rfl
                have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 14 (log q5) 95 rfl rfl
                have q40 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 9 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 95 rfl rfl
                have q41 := RankCircuits.Tropic.Lin.radd _ _ _ _ q38 _ _ q39 _ _ q40 (RankCircuits.Mist.Rule.log_inv q5)
                have q42 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ (@RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@RankCircuits.Tropic.Lin.radd _ q25 q12 _ (@RankCircuits.Tropic.spot_intro _ q25 12 q12 95 rfl rfl) _ _ q38 _ _
                  (@RankCircuits.Tropic.spot_intro _ q25 15 _ 95 rfl rfl) rfl))
                have q43 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 12 q12 95 rfl rfl
                have q44 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) 95 rfl rfl
                have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 10 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) 95 rfl rfl
                have q46 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12
                have q47 := RankCircuits.Tropic.Lin.radd _ _ _ _ q44 _ _ q43 _ _ q45 q46
                have q48 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q25 _ _ (@RankCircuits.Tropic.spot_intro _ q25 18 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 19 _ 95 rfl rfl) _ _ q40
                  (@RankCircuits.Mist.Rule.log_inv q6)) _ (@RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@RankCircuits.Tropic.Lin.radd _ q25 q15 _ (@RankCircuits.Tropic.spot_intro _ q25 17 q15 95 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q25 18 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 20 _ 95 rfl rfl) rfl))
                have q49 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 17 q15 95 rfl rfl
                have q50 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) 95 rfl rfl
                have q51 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 15 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) 95 rfl rfl
                have q52 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15
                have q53 := RankCircuits.Tropic.Lin.radd _ _ _ _ q50 _ _ q49 _ _ q51 q52
                have q54 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q42) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q53 _ q48)
                have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 23 q19 95 rfl rfl
                have q56 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 22 q18 95 rfl rfl
                have q57 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 1 (log q2) 95 rfl rfl
                have q58 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) q18
                have q59 := RankCircuits.Tropic.Lin.radd _ _ _ _ q55 _ _ q56 _ _ q57 q58
                have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 24 (log q20) 95 rfl rfl
                have q61 := RankCircuits.Tropic.Lin.radd _ _ _ _ q57 _ _ q60 _ _ (@RankCircuits.Tropic.spot_intro _ q25 25 _ 95 rfl rfl) rfl
                have q62 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q59) _ q61
                have q63 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) 95 rfl rfl
                have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 20 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) 95 rfl rfl
                have q65 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18
                have q66 := RankCircuits.Tropic.Lin.radd _ _ _ _ q63 _ _ q56 _ _ q64 q65
                have q67 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q25 _ _ (@RankCircuits.Tropic.spot_intro _ q25 26 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 27 _ 95 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q25 25 _ 95 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))
                have q68 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 28 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) 95 rfl rfl
                have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 27 (log q21) 95 rfl rfl
                have q70 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q5) (log q21)
                have q71 := RankCircuits.Tropic.Lin.radd _ _ _ _ q68 _ _ q69 _ _ q39 q70
                have q72 := RankCircuits.Tropic.Lin.radd _ _ _ _ q57 _ _ (@RankCircuits.Tropic.spot_intro _ q25 29 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 30 _ 95 rfl rfl) rfl
                have q73 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q67 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q71 _ q72)
                have q74 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q66 _ q62) _ q73
                have q75 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ q25 _ _ (@RankCircuits.Tropic.spot_intro _ q25 31 _ 95 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q25 32 _ 95 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q25 30 _ 95 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))
                have q76 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 33 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q23)) 95 rfl rfl
                have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 32 (log q23) 95 rfl rfl
                have q78 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 19 (log q6) 95 rfl rfl
                have q79 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log q23)
                have q80 := RankCircuits.Tropic.Lin.radd _ _ _ _ q76 _ _ q77 _ _ q78 q79
                have q81 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 35 (log (Nat.cast d)) 95 rfl rfl
                have q82 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 36 (log q24) 95 rfl rfl
                have q83 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q24) (log (Nat.cast d))
                have q84 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 34 _ 95 rfl rfl) _ _ q81 _ _ q82 q83
                have q85 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q80 _ q84)
                have q86 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 8 (log q4) 95 rfl rfl
                have q87 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q3)
                have q88 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 37 _ 95 rfl rfl) _ _ q27 _ _ q86 q87
                have q89 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q3) (log (Nat.cast d))
                have q90 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 38 _ 95 rfl rfl) _ _ q81 _ _ q27 q89
                have q91 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q88 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q90)
                have q92 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q20) (log q24)
                have q93 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 39 _ 95 rfl rfl) _ _ q82 _ _ q60 q92
                have q94 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 40 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q22) (log q24)) 95 rfl rfl
                have q95 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q25 29 (log q22) 95 rfl rfl
                have q96 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q22) (log q24)
                have q97 := RankCircuits.Tropic.Lin.radd _ _ _ _ q94 _ _ q82 _ _ q95 q96
                have q98 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q91 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q93 _ q97)
                have q99 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q74 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q85 _ q98)
                have q100 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ q54) _ q99
                have q101 := RankCircuits.Tropic.Lin.ofZero _ _ true q19 _ q100
                have q102 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                have q103 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q40 (RankCircuits.Tropic.Step.of_zero _ _ false q102)
                have q104 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)) q103 3
                have q105 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q101 _ q104
                have q107 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q6
                let q110 := Model.rho E.toModel w P
                have q111 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q110 q24
                have q112 := @Iff.mp (q110 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q110 q24)) q111 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                have q114 := fun (q109 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q24) => RankCircuits.Mist.Rule.bridge_np q110 q24 true q112 q109 (@And.left _ _ (@Model.rho_basic _ w P))
                have q115 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q24 q2
                have q116 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q24 q2)) q115 (And.left (Geo.slack_basic E w))
                have q118 := fun (q108 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q2) => RankCircuits.Mist.Rule.bridge_np q24 q2 true q116 q108 (byContradiction q114)
                have q119 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q16 rfl true false
                have q121 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q16 rfl true true
                have q124 := fun (q120 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q16) => have q122 := (Iff.mp q121 (RankCircuits.Tropic.Step.sign_cover _ _ q120) :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q107 (Geo.delta_pos E w pe) q122 :)
                let q125 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q6
                have q126 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q2 q7 1 rfl true
                have q129 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q22 q125
                have q130 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q125)) q129 (@And.right _ _ (@Geo.delta_compare E w _))
                have q133 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q23
                have q134 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q23)) q133 (@And.left _ _ (@Geo.delta_compare E w _))
                have q137 := fun (q106 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) => have q127 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q106 :);
                  have q128 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q125 (@Eq.refl ℝ q125) _ _ (Iff.mp q126 q127) (Iff.mp q119 (byContradiction q124)) :); have q131 := (RankCircuits.Mist.Rule.bridge_nn q22 q125 true q130 q128 :);
                  have q132 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q22 q23 (@Eq.refl ℝ q23) false true (byContradiction q118) q131 :); have q135 := (RankCircuits.Mist.Rule.bridge_nn q6 q23 true q134 q132 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q107 (Geo.delta_pos E w pe) q135 :)
                have q139 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q4
                have q140 := @NeZero.ne _ _ _ (@NeZero.charZero _ _ qi3 _ Complex.instCharZero)
                have q141 := @AbsoluteValue.pos _ ℝ _ semiring partialOrder (World.v w) _ q140
                have q142 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q8 1 rfl
                have q145 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q4 q3
                have q146 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q3)) q145 le
                have q149 := fun (q138 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) => have q143 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q142 q138 :); have q144 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q3 true q143 :);
                  have q147 := (RankCircuits.Mist.Rule.bridge_nn q4 q3 true q146 q144 :); (@Iff.mp (0 < q4) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) q139 q141 q147 :)
                have q150 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q137 q149
                have q151 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q150)
                have q152 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q33 q151
                have q153 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q9 q4
                have q155 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) rfl true true
                have q158 := fun (q154 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) => have q156 := (Iff.mp q155 (RankCircuits.Tropic.Step.of_zero _ _ true q154) :);
                  (@Iff.mp (0 < q4) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) q139 q141 q156 :)
                have q159 := RankCircuits.Tropic.Step.prod_nz _ q9 _ q11 q153 q150 q158
                have q160 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) true (RankCircuits.Mist.Rule.log_mul _ _ _ q153 q159)
                have q161 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q44 q160
                have q162 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 5))) q152 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 11))) q161
                have q163 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q105 _ q162
                have q164 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q11 q5
                have q166 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q5
                have q167 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 q13 rfl true true
                have q170 := fun (q165 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13) => have q168 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q13 true q165 :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q166 (Geo.delta_pos E w ae) (Iff.mp q167 q168) :)
                have q171 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q11 q13 q14 q164 q159 q170
                have q172 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q164 q171)
                have q173 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q50 q172
                have q174 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q14 q6
                have q178 := fun (q175 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q16) => have q176 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q16 true q175 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q107 (Geo.delta_pos E w pe) (Iff.mp q121 q176) :)
                have q179 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q14 q16 q17 q174 q171 q178
                have q180 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q174 q179)
                have q181 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q63 q180
                have q182 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 16))) q173 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 21))) q181
                have q184 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q2 q7 2 rfl
                have q192 := fun (q183 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q185 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) q184 q183 :); have q186 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q185 :);
                  have q187 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q125 rfl _ _ (Iff.mp q126 q186) (Iff.mp q119 (byContradiction q124)) :); have q188 := (RankCircuits.Mist.Rule.bridge_nn q22 q125 true q130 q187 :);
                  have q189 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q22 q23 (@Eq.refl ℝ q23) false true (byContradiction q118) q188 :); have q190 := (RankCircuits.Mist.Rule.bridge_nn q6 q23 true q134 q189 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q107 (Geo.delta_pos E w pe) q190 :)
                have q196 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q21
                have q197 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q21)) q196 (@And.left _ _ (@Geo.delta_compare E w _))
                have q200 := fun (q193 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q20) => have q194 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q20 true q193 :);
                  have q195 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (byContradiction q118) q194 :); have q198 := (RankCircuits.Mist.Rule.bridge_nn q5 q21 true q197 q195 :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q166 (Geo.delta_pos E w ae) q198 :)
                have q201 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q20 q21 rfl q192 q200
                have q202 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) (log q20)) (log q21)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q201)
                have q203 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 26 _ 95 rfl rfl) q202
                have q204 := RankCircuits.Mist.Rule.bridge_lr q5 q21 false q197 (@Iff.mp _ _ q166 (Geo.delta_pos E w ae))
                have q205 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q68 q204
                have q206 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 95 26)) q203 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 28))) q205
                have q207 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q182 _ q206
                have q208 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q163 _ q207
                have q214 := fun (q209 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q22) => have q210 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q22 true q209 :);
                  have q211 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (byContradiction q118) q210 :); have q212 := (RankCircuits.Mist.Rule.bridge_nn q6 q23 true q134 q211 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q107 (Geo.delta_pos E w pe) q212 :)
                have q215 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q22 q23 rfl q192 q214
                have q216 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) (log q22)) (log q23)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q215)
                have q217 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 31 _ 95 rfl rfl) q216
                have q218 := RankCircuits.Mist.Rule.bridge_lr q6 q23 false q134 (@Iff.mp _ _ q107 (Geo.delta_pos E w pe))
                have q219 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q76 q218
                have q220 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 95 31)) q217 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 33))) q219
                have q221 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q24) true log_one
                have q222 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q82 q221
                have q224 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q22 q24
                have q225 := @Iff.mp (q22 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q24)) q224 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                have q230 := fun (q223 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q24) => have q226 := (RankCircuits.Mist.Rule.bridge_nn q22 q24 true q225 q223 :);
                  have q227 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q22 q23 (@Eq.refl ℝ q23) false true (byContradiction q118) q226 :); have q228 := (RankCircuits.Mist.Rule.bridge_nn q6 q23 true q134 q227 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q107 (Geo.delta_pos E w pe) q228 :)
                have q231 := RankCircuits.Tropic.Op.leSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q24 : RankCircuits.Mist.kit.K) :) (((Nat.cast d) : ℝ) :)
                have q232 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast d)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q24 (@Nat.cast Real instNatCast d))) q231 d1
                have q233 := RankCircuits.Mist.Rule.bridge_lr q24 (Nat.cast d) false q232 q230
                have q234 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ (@RankCircuits.Tropic.spot_intro _ q25 34 _ 95 rfl rfl) q233
                have q235 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36))) q222 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 34))) q234
                have q236 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q220 _ q235
                have q237 := RankCircuits.Tropic.Op.eqSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q3 : ℝ) :) (((Nat.cast d) : ℝ) :)
                have q239 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q3) (log q24)
                have q240 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 41 _ 95 rfl rfl) _ _ q82 _ _ q27 q239
                have q241 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q240) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q93 _ q97)
                have q242 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q25 _ q75 _ (@RankCircuits.Tropic.Lin.rzPlus _ q25 _ q80 _ q88)) _ q241
                have q243 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ q54) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q74 _ q242)
                have q244 := RankCircuits.Tropic.Lin.ofZero _ _ true q19 _ q243
                have q245 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q104 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 5))) q152
                have q246 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q244 _ q245
                have q247 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 11))) q161 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 16))) q173
                have q248 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 21))) q181 (RankCircuits.Tropic.Pack.spot (Nat.pow 95 26)) q203
                have q249 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q247 _ q248
                have q250 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q246 _ q249
                have q251 := RankCircuits.Tropic.Op.eqSub RankCircuits.Mist.kit q3 q24
                have q256 := RankCircuits.Mist.Rule.bridge_lr q4 q3 false q146 (@Iff.mp _ _ q139 q141)
                have q257 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ (@RankCircuits.Tropic.spot_intro _ q25 37 _ 95 rfl rfl) q256
                have q259 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q20 q24
                have q260 := @Iff.mp (Model.rho E.toModel w (Packet.α (packet F hj)) ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q20 q24)) q259 (@And.left _ _
                  (@And.right _ _ (@Model.rho_basic _ w _)))
                have q265 := fun (q261 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q20) => have q262 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (byContradiction q118) q261 :);
                  have q263 := (RankCircuits.Mist.Rule.bridge_nn q5 q21 true q197 q262 :); (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q166 (Geo.delta_pos E w ae) q263 :)
                have q266 := RankCircuits.Mist.Rule.bridge_lr q20 q24 false q260 q265
                have q267 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ (@RankCircuits.Tropic.spot_intro _ q25 39 _ 95 rfl rfl) q266
                have q272 := fun (q268 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q22) => have q269 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (byContradiction q118) q268 :);
                  have q270 := (RankCircuits.Mist.Rule.bridge_nn q6 q23 true q134 q269 :); (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q107 (Geo.delta_pos E w pe) q270 :)
                have q273 := RankCircuits.Mist.Rule.bridge_lr q22 q24 false q225 q272
                have q274 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q94 q273
                have q275 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 39))) q267 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 40))) q274
                have q277 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 28))) q205 (RankCircuits.Tropic.Pack.spot (Nat.pow 95 31)) q217
                have q278 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 33))) q219 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36))) q222
                have q279 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q277 _ q278
                have q283 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q17
                have q287 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q3 q8 1 rfl
                have q288 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (@Iff.mpr _ _ (@RankCircuits.Tropic.Step.pow_odd _ q2 q7 1 rfl _) (byContradiction q118)) q287
                have q289 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) rfl true false
                have q290 := Iff.mpr q289 (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ _))
                have q291 := RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q153 false _ q288 q290
                have q295 := fun (q292 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q13) => have q293 := (Iff.mp q167 (RankCircuits.Tropic.Step.sign_cover _ _ q292) :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q166 (Geo.delta_pos E w ae) q293 :)
                have q296 := RankCircuits.Tropic.Step.prod_sign _ _ _ q14 q164 false _ q291 (byContradiction q295)
                have q297 := RankCircuits.Tropic.Step.prod_sign _ _ _ q17 q174 false _ q296 (byContradiction q124)
                have q299 := fun (q286 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q17) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q14 q16 q17 q174 q171 q178 (RankCircuits.Tropic.Step.sign_zero _ _ q297 q286)
                have q311 := fun (q1 : (¬q2 ≤ q2 ^ 3 * q3 ^ 2 / q4 / q5 / q6 :)) => have q285 := (fun (q282 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q17)) =>
                  have q284 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q17)) q283 q282 :); (q1 q284 :) :);
                  have q300 := (RankCircuits.Mist.Rule.bridge_s q2 q17 false q285 q299 :); have q302 := (fun (q238 : ¬(q3 = Nat.cast d ∧ ¬RankCircuits.Mist.Ultra (World.v w))) => have q252 := (And.left (@RankCircuits.Tropic.Op.orElim _ _
                  (@World.loss_cases w _) q238) :); have q253 := (@Iff.mp (q3 = 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q3 q24)) q251 q252 :);
                  have q254 := (RankCircuits.Mist.Rule.bridge_l q3 q24 false (RankCircuits.Tropic.Step.of_zero _ _ false q253) q230 :); have q255 := (RankCircuits.Tropic.Lin.ofGood _ _ true q19 false _ _
                  (@RankCircuits.Tropic.spot_intro _ q25 41 _ 95 rfl rfl) q254 :); have q258 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 37))) q257
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 41)) q255 :); have q276 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q258 _ q275 :); have q280 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q279 _ q276 :);
                  have q281 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q250 _ q280 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q25 true q19 true (RankCircuits.Tropic.Pack.spot (Nat.pow 95 23)) q55
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 95 1)) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 2)) 1) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 3)) 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 95 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 4))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 4))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 8))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 6)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 95 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 10)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 10))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 14))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 12)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 95 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 15))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 15)))) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 95 9)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 18)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 20))))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 20))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 22)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 1))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 1)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 95 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 25)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 26)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 25)))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 28)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 27))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 14)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 29)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 30))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 31)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 30)))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 33)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 32))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 19)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 37)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 3)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 8)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 41)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 3))))) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 39)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 95 24)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 40)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 29))))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)) 3) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 5))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 11))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 95 16)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 21))) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 26)))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 28))) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 31)))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 33))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36)))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 37))) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 41))) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 39))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 40))))))) q281 0
                  (@RankCircuits.Tropic.checked _ q25 _ 95 rfl rfl) q300 :) :); have q303 := (@Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q3
                  (@Nat.cast Real instNatCast d))) q237 (And.left (byContradiction q302)) :); have q304 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log
                  (Nat.cast d))) false (RankCircuits.Mist.Rule.bridge_eq _ _ q303) :); have q305 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@RankCircuits.Tropic.spot_intro _ q25 38 _ 95 rfl rfl) q304 :);
                  have q306 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 37))) q257 (RankCircuits.Tropic.Pack.spot (Nat.pow 95 38)) q305 :);
                  have q307 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q306 _ q275 :); have q308 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q236 _ q307 :); have q309 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q208 _ q308 :);
                  (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q25 true q19 true (RankCircuits.Tropic.Pack.spot (Nat.pow 95 23)) (@RankCircuits.Tropic.spot_intro _ _ 23 _ 95 rfl rfl) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 1)) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 2)) 1) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 3)) 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 4))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 4))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 8))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 6)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 10)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 10))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 14)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 15))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 15))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 19)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 20))))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 22)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 20)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 95 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 1))))) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 25))))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 26)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 25))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 95 28)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 14)))) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 29))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 30)))))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 31))
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 95 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 30))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 33)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 19))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 34)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 35))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 37)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 8)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 38)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 35))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 3))))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 39)) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 24)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 40))
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 29))))))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 95 9)) 3))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 11)))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 16))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 95 21)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 26)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 28)))))) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 95 31)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 33))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 34)))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 37))) (RankCircuits.Tropic.Pack.spot (Nat.pow 95 38)))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 39))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 95 40))))))) q309 0
                     (@RankCircuits.Tropic.checked _ q25 _ 95 rfl rfl) q300 :)
                exact byContradiction q311)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3
                let q2 := World.loss w (Nat.cast d)
                let q3 := Geo.slack E w
                let q4 := DFunLike.coe (World.v w) (Nat.cast d)
                let q5 := E.delta w α
                let q6 := E.delta w (F.b + d • P)
                let q7 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 3
                let q8 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 2
                let q9 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q7 q8
                let q10 := log q9
                let q11 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q9 q4
                let q12 := log q11
                let q13 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5
                let q14 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q11 q5
                let q15 := log q14
                let q16 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q6
                let q17 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q14 q6
                let q18 := log q17
                let q19 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) q18
                let q20 := Model.rho E.toModel w α
                let q21 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q20
                let q22 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q5
                let q23 := Model.rho E.toModel w (F.b + d • P)
                let q24 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q23
                let q25 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 0 (log q7) 197 rfl rfl
                have q27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 2 (log q8) 197 rfl rfl
                have q28 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 4 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) 197 rfl rfl
                have q29 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8))
                have q30 := RankCircuits.Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29
                have q31 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q30) 2
                have q32 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 197 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 3 _ 197 rfl rfl) 1 2 (@RankCircuits.Mist.Rule.log_pow q2 2)) 2) _ q31
                have q33 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 197 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 1 _ 197 rfl rfl) 1 3 (@RankCircuits.Mist.Rule.log_pow q3 3)) 2) _ q32
                have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 6 q10 197 rfl rfl
                have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 7 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) 197 rfl rfl
                have q36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 10 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) 197 rfl rfl
                have q37 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)))
                have q38 := RankCircuits.Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q36 q37
                have q39 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q38) 2
                have q40 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 7 _ 197 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 8 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 197 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q4)) 2) _ q39
                have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 5 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) 197 rfl rfl
                have q42 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10
                have q43 := RankCircuits.Tropic.Lin.radd _ _ _ _ q41 _ _ q34 _ _ q28 q42
                have q44 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q43 2) _ q40
                have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 12 q12 197 rfl rfl
                have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 13 (log q13) 197 rfl rfl
                have q47 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 15 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) 197 rfl rfl
                have q48 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                have q49 := RankCircuits.Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q47 q48
                have q50 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q49) 2
                have q51 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 13 _ 197 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 14 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 197 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q5)) 2) _ q50
                have q52 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) 197 rfl rfl
                have q53 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12
                have q54 := RankCircuits.Tropic.Lin.radd _ _ _ _ q52 _ _ q45 _ _ q36 q53
                have q55 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q54 2) _ q51
                have q56 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) 197 rfl rfl
                have q57 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 17 q15 197 rfl rfl
                have q58 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15
                have q59 := RankCircuits.Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q47 q58
                have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 18 (log q16) 197 rfl rfl
                have q61 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 19 (log q6) 197 rfl rfl
                have q62 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 9 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 197 rfl rfl
                have q63 := RankCircuits.Tropic.Lin.radd _ _ _ _ q60 _ _ q61 _ _ q62 (RankCircuits.Mist.Rule.log_inv q6)
                have q64 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q59 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q63 2)
                have q65 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ q15 _ q57 _ _ q60 _ _ (@RankCircuits.Tropic.spot_intro _ _ 20 _ 197 rfl rfl) rfl)) 2
                have q66 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) 197 rfl rfl
                have q67 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 22 q18 197 rfl rfl
                have q68 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 20 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) 197 rfl rfl
                have q69 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18
                have q70 := RankCircuits.Tropic.Lin.radd _ _ _ _ q66 _ _ q67 _ _ q68 q69
                have q71 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q65 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q70 2)
                have q72 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q64 _ q71)
                have q73 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q44) _ q72
                have q74 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) q18
                have q75 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 23 q19 197 rfl rfl) _ _ q67 _ _ (@RankCircuits.Tropic.spot_intro _ _ 3 _ 197 rfl rfl) q74
                have q76 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q75) 2
                have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 26 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) 197 rfl rfl
                have q78 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 27 (log q21) 197 rfl rfl
                have q79 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 25 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) 197 rfl rfl
                have q80 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)
                have q81 := RankCircuits.Tropic.Lin.radd _ _ _ _ q77 _ _ q78 _ _ q79 q80
                have q82 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q81) 3
                have q83 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 197 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 24 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 25 _ 197 rfl rfl) rfl) 3) _ q82
                have q84 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 1 (log q3) 197 rfl rfl
                have q85 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 14 (log q5) 197 rfl rfl
                have q86 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 29 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) 197 rfl rfl
                have q87 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5))
                have q88 := RankCircuits.Tropic.Lin.radd _ _ _ _ q84 _ _ q85 _ _ q86 q87
                have q89 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 30 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 31 _ 197 rfl rfl) _ _ q86
                  (@RankCircuits.Tropic.Op.subRow _ _ _))
                have q90 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 28 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) 197 rfl rfl
                have q91 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q5) (log q21)
                have q92 := RankCircuits.Tropic.Lin.radd _ _ _ _ q90 _ _ q78 _ _ q85 q91
                have q93 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q92 3) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q88 _ q89)
                have q94 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q76 _ q83) _ q93
                have q95 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 35 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)) 197 rfl rfl
                have q96 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 36 (log q24) 197 rfl rfl
                have q97 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                      (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                      (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                      RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                      RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                      (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                      (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16)
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16))))))
                                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                  (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29
                  (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24))))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)))))) }) 34 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) 197 rfl rfl
                have q98 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)
                have q99 := RankCircuits.Tropic.Lin.radd _ _ _ _ q95 _ _ q96 _ _ q97 q98
                have q100 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q99) 2
                have q101 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ q84 _ _ (@RankCircuits.Tropic.spot_intro _ _ 33 _ 197 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 34 _ 197 rfl rfl) rfl) 2) _ q100
                have q102 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 32 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20)
                  (log q22)) 197 rfl rfl
                have q103 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 31 (log q22) 197 rfl rfl
                have q104 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 24 (log q20) 197 rfl rfl
                have q105 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q20) (log q22)
                have q106 := RankCircuits.Tropic.Lin.radd _ _ _ _ q102 _ _ q103 _ _ q104 q105
                have q107 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 37 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6)
                  (log q24)) 197 rfl rfl
                have q108 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log q24)
                have q109 := RankCircuits.Tropic.Lin.radd _ _ _ _ q107 _ _ q96 _ _ q61 q108
                have q110 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q2)
                have q111 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 38 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                  (log q2)) 197 rfl rfl
                have q112 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 3 (log q2) 197 rfl rfl
                have q113 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 8 (log q4) 197 rfl rfl
                have q114 := RankCircuits.Tropic.Lin.radd _ _ _ _ q111 _ _ q112 _ _ q113 q110
                have q115 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q109 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q114 2)
                have q116 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q20) (log q25)
                have q117 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 39 _ 197 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 40 _ 197 rfl rfl) _ _ q104 q116
                have q118 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 41 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23)
                  (log q25)) 197 rfl rfl
                have q119 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 40 (log q25) 197 rfl rfl
                have q120 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 33 (log q23) 197 rfl rfl
                have q121 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q23) (log q25)
                have q122 := RankCircuits.Tropic.Lin.radd _ _ _ _ q118 _ _ q119 _ _ q120 q121
                have q123 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q117 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q122 2)
                have q124 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q106 _ q101) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q115 _ q123)
                have q125 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q73 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q94 _ q124)
                have q126 := RankCircuits.Tropic.Lin.ofZero _ _ true q19 _ q125
                have q127 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                have q128 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q62 (RankCircuits.Tropic.Step.of_zero _ _ false q127)
                have q129 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 197 9)) q128 6
                have q130 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q126 _ q129
                have q132 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q6
                let q135 := Model.rho E.toModel w P
                have q136 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q135 q25
                have q137 := @Iff.mp (q135 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q135 q25)) q136 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                have q139 := fun (q134 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q25) => RankCircuits.Mist.Rule.bridge_np q135 q25 true q137 q134 (@And.left _ _ (@Model.rho_basic _ w P))
                have q140 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q25 q3
                have q141 := @Iff.mp (1 ≤ q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q25 q3)) q140 (And.left (Geo.slack_basic E w))
                have q143 := fun (q133 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) => RankCircuits.Mist.Rule.bridge_np q25 q3 true q141 q133 (byContradiction q139)
                have q144 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q16 rfl true false
                have q146 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q16 rfl true true
                have q149 := fun (q145 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q16) => have q147 := (Iff.mp q146 (RankCircuits.Tropic.Step.sign_cover _ _ q145) :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q132 (Geo.delta_pos E w pe) q147 :)
                let q150 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q6
                have q151 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q7 1 rfl true
                have q154 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q23 q150
                have q155 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 q150)) q154 (@And.right _ _ (@Geo.delta_compare E w _))
                have q158 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q24
                have q159 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q24)) q158 (@And.left _ _ (@Geo.delta_compare E w _))
                have q162 := fun (q131 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) => have q152 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q131 :);
                  have q153 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q150 (@Eq.refl ℝ q150) _ _ (Iff.mp q151 q152) (Iff.mp q144 (byContradiction q149)) :); have q156 := (RankCircuits.Mist.Rule.bridge_nn q23 q150 true q155 q153 :);
                  have q157 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q23 q24 (@Eq.refl ℝ q24) false true (byContradiction q143) q156 :); have q160 := (RankCircuits.Mist.Rule.bridge_nn q6 q24 true q159 q157 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q132 (Geo.delta_pos E w pe) q160 :)
                have q164 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q4
                have q165 := @NeZero.ne _ _ _ (@NeZero.charZero _ _ qi3 _ Complex.instCharZero)
                have q166 := @AbsoluteValue.pos _ ℝ _ semiring partialOrder (World.v w) _ q165
                have q167 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q2 q8 1 rfl
                have q170 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q4 q2
                have q171 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q2)) q170 le
                have q174 := fun (q163 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) => have q168 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) q167 q163 :); have q169 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q168 :);
                  have q172 := (RankCircuits.Mist.Rule.bridge_nn q4 q2 true q171 q169 :); (@Iff.mp (0 < q4) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) q164 q166 q172 :)
                have q175 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q162 q174
                have q176 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q175)
                have q177 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q41 q176
                have q178 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5))) q177 2
                have q179 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q9 q4
                have q181 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) rfl true true
                have q184 := fun (q180 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) => have q182 := (Iff.mp q181 (RankCircuits.Tropic.Step.of_zero _ _ true q180) :);
                  (@Iff.mp (0 < q4) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) q164 q166 q182 :)
                have q185 := RankCircuits.Tropic.Step.prod_nz _ q9 _ q11 q179 q175 q184
                have q186 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) true (RankCircuits.Mist.Rule.log_mul _ _ _ q179 q185)
                have q187 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q52 q186
                have q188 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 11))) q187 2
                have q189 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q178 _ q188
                have q190 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q130 _ q189
                have q191 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q11 q5
                have q193 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q5
                have q194 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 q13 rfl true true
                have q197 := fun (q192 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13) => have q195 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q13 true q192 :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q193 (Geo.delta_pos E w ae) (Iff.mp q194 q195) :)
                have q198 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q11 q13 q14 q191 q185 q197
                have q199 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q191 q198)
                have q200 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q56 q199
                have q201 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 16))) q200 2
                have q202 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q14 q6
                have q206 := fun (q203 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q16) => have q204 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q16 true q203 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q132 (Geo.delta_pos E w pe) (Iff.mp q146 q204) :)
                have q207 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q14 q16 q17 q202 q198 q206
                have q208 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q202 q207)
                have q209 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q66 q208
                have q210 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 21))) q209 2
                have q211 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q201 _ q210
                have q213 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q7 2 rfl
                have q221 := fun (q212 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q214 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q213 q212 :); have q215 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q214 :);
                  have q216 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q150 rfl _ _ (Iff.mp q151 q215) (Iff.mp q144 (byContradiction q149)) :); have q217 := (RankCircuits.Mist.Rule.bridge_nn q23 q150 true q155 q216 :);
                  have q218 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q23 q24 (@Eq.refl ℝ q24) false true (byContradiction q143) q217 :); have q219 := (RankCircuits.Mist.Rule.bridge_nn q6 q24 true q159 q218 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q132 (Geo.delta_pos E w pe) q219 :)
                have q225 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q21
                have q226 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q21)) q225 (@And.left _ _ (@Geo.delta_compare E w _))
                have q229 := fun (q222 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q20) => have q223 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q20 true q222 :);
                  have q224 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (byContradiction q143) q223 :); have q227 := (RankCircuits.Mist.Rule.bridge_nn q5 q21 true q226 q224 :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q193 (Geo.delta_pos E w ae) q227 :)
                have q230 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q20 q21 rfl q221 q229
                have q231 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q230)
                have q232 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q77 q231
                have q233 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 197 26)) q232 3
                have q234 := RankCircuits.Mist.Rule.bridge_lr q5 q21 false q226 (@Iff.mp _ _ q193 (Geo.delta_pos E w ae))
                have q235 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q90 q234
                have q236 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 28))) q235 3
                have q237 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q233 _ q236
                have q238 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q211 _ q237
                have q239 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q190 _ q238
                have q241 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 q13 rfl false false
                have q244 := fun (q240 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) => have q242 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q13 true (Iff.mpr q241 q240) :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q193 (Geo.delta_pos E w ae) (Iff.mp q194 q242) :)
                have q245 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q5 q22 rfl q221 q244
                have q246 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q245)
                have q247 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 30 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22)) 197 rfl rfl
                have q248 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q247 q246
                have q253 := fun (q249 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q20) => have q250 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (byContradiction q143) q249 :);
                  have q251 := (RankCircuits.Mist.Rule.bridge_nn q5 q21 true q226 q250 :); (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q193 (Geo.delta_pos E w ae) q251 :)
                have q254 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q20 q22
                have q255 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q20 q22)) q254 (@And.right _ _ (@Geo.delta_compare E w _))
                have q256 := RankCircuits.Mist.Rule.bridge_lr q20 q22 false q255 q253
                have q257 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q102 q256
                have q258 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 197 30)) q248 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 32))) q257
                have q264 := fun (q259 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q23) => have q260 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q23 true q259 :);
                  have q261 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q24 rfl _ _ (byContradiction q143) q260 :); have q262 := (RankCircuits.Mist.Rule.bridge_nn q6 q24 true q159 q261 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q132 (Geo.delta_pos E w pe) q262 :)
                have q265 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q23 q24 rfl q221 q264
                have q266 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q265)
                have q267 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q95 q266
                have q268 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 197 35)) q267 2
                have q269 := RankCircuits.Mist.Rule.bridge_lr q6 q24 false q159 (@Iff.mp _ _ q132 (Geo.delta_pos E w pe))
                have q270 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q107 q269
                have q271 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 37))) q270 2
                have q272 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q268 _ q271
                have q273 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q258 _ q272
                have q274 := RankCircuits.Mist.Rule.bridge_lr q4 q2 false q171 (@Iff.mp _ _ q164 q166)
                have q275 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q111 q274
                have q276 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 38))) q275 2
                have q277 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q25) true log_one
                have q278 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q119 q277
                have q279 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 40))) q278 4
                have q280 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q279 _ q276
                have q281 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q20 q25
                have q282 := @Iff.mp (Model.rho E.toModel w (Packet.α (packet F hj)) ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q20 q25)) q281 (@And.left _ _
                  (@And.right _ _ (@Model.rho_basic _ w _)))
                have q283 := RankCircuits.Mist.Rule.bridge_lr q20 q25 false q282 q253
                have q284 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                       (fun h => log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                       (fun h => log q2) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h =>
                                                                                       RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h =>
                                                                                       log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                                                                                       (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15
                  (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) 39 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20)
                  (log q25)) 197 rfl rfl
                have q285 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q284 q283
                have q286 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 39))) q285 2
                have q287 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q23 q25
                have q288 := @Iff.mp (q23 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 q25)) q287 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                have q293 := fun (q289 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q23) => have q290 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q24 rfl _ _ (byContradiction q143) q289 :);
                  have q291 := (RankCircuits.Mist.Rule.bridge_nn q6 q24 true q159 q290 :); (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q132 (Geo.delta_pos E w pe) q291 :)
                have q294 := RankCircuits.Mist.Rule.bridge_lr q23 q25 false q288 q293
                have q295 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q118 q294
                have q296 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 41))) q295 2
                have q297 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q286 _ q296
                have q298 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q280 _ q297
                have q299 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q273 _ q298
                have q300 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q239 _ q299
                have q302 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q17
                have q306 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q2 q8 1 rfl
                have q307 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (@Iff.mpr _ _ (@RankCircuits.Tropic.Step.pow_odd _ q3 q7 1 rfl _) (byContradiction q143)) q306
                have q308 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) rfl true false
                have q309 := Iff.mpr q308 (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ _))
                have q310 := RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q179 false _ q307 q309
                have q314 := fun (q311 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q13) => have q312 := (Iff.mp q194 (RankCircuits.Tropic.Step.sign_cover _ _ q311) :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q193 (Geo.delta_pos E w ae) q312 :)
                have q315 := RankCircuits.Tropic.Step.prod_sign _ _ _ q14 q191 false _ q310 (byContradiction q314)
                have q316 := RankCircuits.Tropic.Step.prod_sign _ _ _ q17 q202 false _ q315 (byContradiction q149)
                have q318 := fun (q305 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q17) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q14 q16 q17 q202 q198 q206 (RankCircuits.Tropic.Step.sign_zero _ _ q316 q305)
                have q321 := fun (q1 : (¬q2 ≤ q3 ^ 3 * q2 ^ 2 / q4 / q5 / q6 :)) => have q304 := (fun (q301 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q17)) =>
                  have q303 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q17)) q302 q301 :); (q1 q303 :) :);
                  have q319 := (RankCircuits.Mist.Rule.bridge_s q2 q17 false q304 q318 :);
                  (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 197, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h =>
                                                                             log q7) fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log q2)
                                                                             fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                             (log q7) (log q8)) q10) fun h => q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q4) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))))
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h =>
                                                                             RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log
                                                                             (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q12)
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q13) fun h => log q5))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12 (log q13))
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q12
                                                                             (log q13)) q15) fun h => q15)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h =>
                                                                             log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30
                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                     (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q15 (log q16)) q18) fun h => q18) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (fun h => q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q20)
                     fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (fun h =>
                     RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q20)) (log q21)) fun h => log q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h =>
                     RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q21)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) fun h =>
                     RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q22))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q22) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q22))
                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h => log q23) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) fun h =>
                     RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q23)) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => log q24) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q24)) fun h =>
                     RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q20) (log q25))
                     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log q25)))))) }) true q19 true (RankCircuits.Tropic.Pack.spot (Nat.pow 197 23))
                     (@RankCircuits.Tropic.spot_intro _ _ 23 _ 197 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 1)) 3))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 3)) 2))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 0))
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 4))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 6))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 4)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 9)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 7))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 10))))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 10)))) 2) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 14)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 9)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 15))))) 2))) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 16)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 15)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 9)))) 2)) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 17)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 20))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 20)))) 2))))) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 3))))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 24))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 25)))) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 26)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 25))))) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 28)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 27))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 14)))) 3) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 1))
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 29)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 30)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 29))))))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 32)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 24)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 33))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 34)))) 2)
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 35)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 36))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 34))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 37)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 36))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 19)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 38))
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 8)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 39)) (RankCircuits.Tropic.Pack.spot (Nat.pow 197 40))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 24)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 41))
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 33)))) 2)))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 9)) 6)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 5))) 2) (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 11))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 21))) 2)) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 26)) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 28))) 3))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 197 30)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 32)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 197 35)) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 197 37))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 197 40))) 4) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 38))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 39))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 197 41))) 2))))) q300 1
                     (@RankCircuits.Tropic.checked _ _ _ 197 rfl rfl) q319 :)
                exact byContradiction q321)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3
                let q2 := DFunLike.coe (World.v w) (Nat.cast d)
                let q3 := Geo.slack E w
                let q4 := World.loss w (Nat.cast d)
                let q5 := E.delta w α
                let q6 := E.delta w (F.b + d • P)
                let q7 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 3
                let q8 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q4 2
                let q9 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q7 q8
                let q10 := log q9
                let q11 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q2
                let q12 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q9 q2
                let q13 := log q12
                let q14 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5
                let q15 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q12 q5
                let q16 := log q15
                let q17 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q6
                let q18 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q15 q6
                let q19 := log q18
                let q20 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q18
                let q21 := log q20
                let q22 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                let q23 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q22) q21
                let q24 := Model.rho E.toModel w α
                let q25 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q24
                let q26 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q5
                let q27 := Model.rho E.toModel w (F.b + d • P)
                let q28 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q27
                let q29 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 233, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                   (fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log q3) fun h => log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                   (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) fun h =>
                                                                                   RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => q10)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log q11) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                                                                   RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                                   RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log q11)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log q11)) q13)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q13)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q14) fun h => log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h =>
                                                                                   RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                                                   RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) fun h => q16)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q17)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q6) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q19) fun h =>
                                                                                   RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (fun h => q21) fun h => q23)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (fun h => log q22)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => log q24) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q24)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q24)) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q25))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q26)) fun h => log q26)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 41 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q24) (log q26)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => log q27) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q27))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q27)) (log q28)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q28) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6)
                  (log q28)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 44 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 42 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q22) (log (Nat.cast d)))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 43 (fun h => log (Nat.cast d)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log (Nat.cast d)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 45
                  (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q24) (log q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 46 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q27) (log q22)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q22)))))) }
                have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 0 (log q7) 233 rfl rfl
                have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 2 (log q8) 233 rfl rfl
                have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 4 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) 233 rfl rfl
                have q33 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8))
                have q34 := RankCircuits.Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33
                have q35 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q34) 2
                have q36 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 3 _ 233 rfl rfl) 1 2 (@RankCircuits.Mist.Rule.log_pow q4 2)) 2) _ q35
                have q37 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 1 _ 233 rfl rfl) 1 3 (@RankCircuits.Mist.Rule.log_pow q3 3)) 2) _ q36
                have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 6 q10 233 rfl rfl
                have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 5 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) 233 rfl rfl
                have q40 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10
                have q41 := RankCircuits.Tropic.Lin.radd _ _ _ _ q39 _ _ q38 _ _ q32 q40
                have q42 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 7 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 8 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 9 _ 233 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q2)) 2
                have q43 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q41 2) _ q42
                have q44 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 q10 _ q38 _ _ (@RankCircuits.Tropic.spot_intro _ q29 7 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 10 _ 233 rfl rfl) rfl)) 2
                have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 12 q13 233 rfl rfl
                have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log q11)) q13) 233 rfl rfl
                have q47 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 10 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log q11)) 233 rfl rfl
                have q48 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log q11)) q13
                have q49 := RankCircuits.Tropic.Lin.radd _ _ _ _ q46 _ _ q45 _ _ q47 q48
                have q50 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q49 2)
                have q51 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ q50)
                have q52 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 q13 _ q45 _ _ (@RankCircuits.Tropic.spot_intro _ q29 13 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 15 _ 233 rfl rfl) rfl)) 2
                have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 17 q16 233 rfl rfl
                have q54 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) 233 rfl rfl
                have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 15 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) 233 rfl rfl
                have q56 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16
                have q57 := RankCircuits.Tropic.Lin.radd _ _ _ _ q54 _ _ q53 _ _ q55 q56
                have q58 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q52 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q57 2)
                have q59 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 13 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 14 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 9 _ 233 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q5)) 2) _ q58
                have q60 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 q16 _ q53 _ _ (@RankCircuits.Tropic.spot_intro _ q29 18 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 20 _ 233 rfl rfl) rfl)) 2
                have q61 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 18 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 19 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 9 _ 233 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q6)) 2) _ q60
                have q62 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 8 _ 233 rfl rfl) q19 _
                  (@RankCircuits.Tropic.spot_intro _ q29 22 q19 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 23 _ 233 rfl rfl) rfl)) 2
                have q63 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 22 q19 233 rfl rfl
                have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) 233 rfl rfl
                have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 20 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) 233 rfl rfl
                have q66 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19
                have q67 := RankCircuits.Tropic.Lin.radd _ _ _ _ q64 _ _ q63 _ _ q65 q66
                have q68 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q67 2) _ q62
                have q69 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q61 _ q68)
                have q70 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 26 q23 233 rfl rfl
                have q71 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 25 q21 233 rfl rfl
                have q72 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 27 (log q22) 233 rfl rfl
                have q73 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q22) q21
                have q74 := RankCircuits.Tropic.Lin.radd _ _ _ _ q70 _ _ q71 _ _ q72 q73
                have q75 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q74) 2
                have q76 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ (@RankCircuits.Tropic.Lin.rzTimes _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 1 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 28 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 29 _ 233 rfl rfl) rfl) 3)
                have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 24 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21) 233 rfl rfl
                have q78 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 23 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) 233 rfl rfl
                have q79 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21
                have q80 := RankCircuits.Tropic.Lin.radd _ _ _ _ q77 _ _ q71 _ _ q78 q79
                have q81 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q80 2) _ q76
                have q82 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 30 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 31 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 29 _ 233 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 3
                have q83 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 14 (log q5) 233 rfl rfl
                have q84 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 32 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q25)) 233 rfl rfl
                have q85 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 31 (log q25) 233 rfl rfl
                have q86 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q5) (log q25)
                have q87 := RankCircuits.Tropic.Lin.radd _ _ _ _ q84 _ _ q85 _ _ q83 q86
                have q88 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q82 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q87 3)
                have q89 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 1 _ 233 rfl rfl) _ _ q83 _ _ (@RankCircuits.Tropic.spot_intro _ q29 33 _ 233 rfl rfl) rfl) _
                  (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 34 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 35 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 33 _ 233 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _)))
                have q90 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q81 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q88 _ q89)
                have q91 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 28 (log q24) 233 rfl rfl
                have q92 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 36 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q24) (log q26)) 233 rfl rfl
                have q93 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 35 (log q26) 233 rfl rfl
                have q94 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q24) (log q26)
                have q95 := RankCircuits.Tropic.Lin.radd _ _ _ _ q92 _ _ q93 _ _ q91 q94
                have q96 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 1 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 37 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 38 _ 233 rfl rfl) rfl) 2
                have q97 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 39 _ 233 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 40 _ 233 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 38 _ 233 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 2
                have q98 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 41 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q28)) 233 rfl rfl
                have q99 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 40 (log q28) 233 rfl rfl
                have q100 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 19 (log q6) 233 rfl rfl
                have q101 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log q28)
                have q102 := RankCircuits.Tropic.Lin.radd _ _ _ _ q98 _ _ q99 _ _ q100 q101
                have q103 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q97 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q102 2)
                have q104 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q95 _ q96) _ q103
                have q105 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 43 (log (Nat.cast d)) 233 rfl rfl
                have q106 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 3 (log q4) 233 rfl rfl
                have q107 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log (Nat.cast d))
                have q108 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 44 _ 233 rfl rfl) _ _ q105 _ _ q106 q107
                have q109 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q108) 4
                have q110 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q22) (log (Nat.cast d))
                have q111 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 42 _ 233 rfl rfl) _ _ q105 _ _ q72 q110
                have q112 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q111 4) _ q109
                have q113 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q24) (log q22)
                have q114 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 45 _ 233 rfl rfl) _ _ q72 _ _ q91 q113
                have q115 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 46 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q27) (log q22)) 233 rfl rfl
                have q116 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 37 (log q27) 233 rfl rfl
                have q117 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q27) (log q22)
                have q118 := RankCircuits.Tropic.Lin.radd _ _ _ _ q115 _ _ q72 _ _ q116 q117
                have q119 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q114 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q118 2)
                have q120 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q104 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q112 _ q119)
                have q121 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ q69) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q90 _ q120)
                have q122 := RankCircuits.Tropic.Lin.ofZero _ _ true q23 _ q121
                have q123 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 9 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 233 rfl rfl
                have q124 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                have q125 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q123 (RankCircuits.Tropic.Step.of_zero _ _ false q124)
                have q126 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 233 9)) q125 6
                have q127 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q122 _ q126
                have q129 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q6
                let q132 := Model.rho E.toModel w P
                have q133 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q132 q22
                have q134 := @Iff.mp (q132 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q132 q22)) q133 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                have q136 := fun (q131 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q22) => RankCircuits.Mist.Rule.bridge_np q132 q22 true q134 q131 (@And.left _ _ (@Model.rho_basic _ w P))
                have q137 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q22 q3
                have q138 := @Iff.mp (1 ≤ q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q3)) q137 (And.left (Geo.slack_basic E w))
                have q140 := fun (q130 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) => RankCircuits.Mist.Rule.bridge_np q22 q3 true q138 q130 (byContradiction q136)
                have q141 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q17 rfl true false
                have q143 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q17 rfl true true
                have q146 := fun (q142 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q17) => have q144 := (Iff.mp q143 (RankCircuits.Tropic.Step.sign_cover _ _ q142) :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q129 (Geo.delta_pos E w pe) q144 :)
                let q147 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q6
                have q148 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q7 1 rfl true
                have q151 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q27 q147
                have q152 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q27 q147)) q151 (@And.right _ _ (@Geo.delta_compare E w _))
                have q155 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q28
                have q156 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q28)) q155 (@And.left _ _ (@Geo.delta_compare E w _))
                have q159 := fun (q128 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) => have q149 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q128 :);
                  have q150 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q147 (@Eq.refl ℝ q147) _ _ (Iff.mp q148 q149) (Iff.mp q141 (byContradiction q146)) :); have q153 := (RankCircuits.Mist.Rule.bridge_nn q27 q147 true q152 q150 :);
                  have q154 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q27 q28 (@Eq.refl ℝ q28) false true (byContradiction q140) q153 :); have q157 := (RankCircuits.Mist.Rule.bridge_nn q6 q28 true q156 q154 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q129 (Geo.delta_pos E w pe) q157 :)
                have q161 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q2
                have q162 := @NeZero.ne _ _ _ (@NeZero.charZero _ _ qi3 _ Complex.instCharZero)
                have q163 := @AbsoluteValue.pos _ ℝ _ semiring partialOrder (World.v w) _ q162
                have q164 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q4 q8 1 rfl
                have q167 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q4
                have q168 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q4)) q167 le
                have q171 := fun (q160 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) => have q165 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) q164 q160 :); have q166 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q4 true q165 :);
                  have q169 := (RankCircuits.Mist.Rule.bridge_nn q2 q4 true q168 q166 :); (@Iff.mp (0 < q2) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) q161 q163 q169 :)
                have q172 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q159 q171
                have q173 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q7) (log q8)) q10) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q172)
                have q174 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q39 q173
                have q175 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 5))) q174 2
                have q176 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q9 q2
                have q178 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q2 q11 rfl true true
                have q181 := fun (q177 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q11) => have q179 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q11 true q177 :);
                  (@Iff.mp (0 < q2) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) q161 q163 (Iff.mp q178 q179) :)
                have q182 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q9 q11 q12 q176 q172 q181
                have q183 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log q11)) q13) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q176 q182)
                have q184 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q46 q183
                have q185 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 11))) q184 2
                have q186 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q175 _ q185
                have q187 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q127 _ q186
                have q188 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q12 q5
                have q190 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q5
                have q191 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 q14 rfl true true
                have q194 := fun (q189 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q14) => have q192 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true q189 :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q190 (Geo.delta_pos E w ae) (Iff.mp q191 q192) :)
                have q195 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q12 q14 q15 q188 q182 q194
                have q196 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q188 q195)
                have q197 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q54 q196
                have q198 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 16))) q197 2
                have q199 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q15 q6
                have q203 := fun (q200 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q17) => have q201 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q17 true q200 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q129 (Geo.delta_pos E w pe) (Iff.mp q143 q201) :)
                have q204 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q17 q18 q199 q195 q203
                have q205 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q199 q204)
                have q206 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q64 q205
                have q207 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 21))) q206 2
                have q208 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q198 _ q207
                have q210 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q2 q11 rfl false false
                have q213 := fun (q209 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q211 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q11 true (Iff.mpr q210 q209) :);
                  (@Iff.mp (0 < q2) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) q161 q163 (Iff.mp q178 q211) :)
                have q214 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q18 q20 rfl q213 q204
                have q215 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q2) q19) q21) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q214)
                have q216 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q77 q215
                have q217 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 24))) q216 2
                have q218 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q22) true log_one
                have q219 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ q72 q218
                have q220 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27))) q219 2
                have q222 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q7 2 rfl
                have q230 := fun (q221 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q223 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q222 q221 :); have q224 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q223 :);
                  have q225 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q147 rfl _ _ (Iff.mp q148 q224) (Iff.mp q141 (byContradiction q146)) :); have q226 := (RankCircuits.Mist.Rule.bridge_nn q27 q147 true q152 q225 :);
                  have q227 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q27 q28 (@Eq.refl ℝ q28) false true (byContradiction q140) q226 :); have q228 := (RankCircuits.Mist.Rule.bridge_nn q6 q28 true q156 q227 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q129 (Geo.delta_pos E w pe) q228 :)
                have q234 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q25
                have q235 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q25)) q234 (@And.left _ _ (@Geo.delta_compare E w _))
                have q238 := fun (q231 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q24) => have q232 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q24 true q231 :);
                  have q233 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (byContradiction q140) q232 :); have q236 := (RankCircuits.Mist.Rule.bridge_nn q5 q25 true q235 q233 :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q190 (Geo.delta_pos E w ae) q236 :)
                have q239 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q24 q25 rfl q230 q238
                have q240 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q24)) (log q25)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q239)
                have q241 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 30 _ 233 rfl rfl) q240
                have q242 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 233 30)) q241 3
                have q243 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q220 _ q242
                have q244 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q217 _ q243
                have q245 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q208 _ q244
                have q246 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q187 _ q245
                have q247 := RankCircuits.Mist.Rule.bridge_lr q5 q25 false q235 (@Iff.mp _ _ q190 (Geo.delta_pos E w ae))
                have q248 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ q84 q247
                have q249 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 32))) q248 3
                have q251 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 q14 rfl false false
                have q254 := fun (q250 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) => have q252 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true (Iff.mpr q251 q250) :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q190 (Geo.delta_pos E w ae) (Iff.mp q191 q252) :)
                have q255 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q5 q26 rfl q230 q254
                have q256 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q5)) (log q26)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q255)
                have q257 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 34 _ 233 rfl rfl) q256
                have q258 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q249 (RankCircuits.Tropic.Pack.spot (Nat.pow 233 34)) q257
                have q263 := fun (q259 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q24) => have q260 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (byContradiction q140) q259 :);
                  have q261 := (RankCircuits.Mist.Rule.bridge_nn q5 q25 true q235 q260 :); (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q190 (Geo.delta_pos E w ae) q261 :)
                have q264 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q24 q26
                have q265 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q24 q26)) q264 (@And.right _ _ (@Geo.delta_compare E w _))
                have q266 := RankCircuits.Mist.Rule.bridge_lr q24 q26 false q265 q263
                have q267 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ q92 q266
                have q273 := fun (q268 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q27) => have q269 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q27 true q268 :);
                  have q270 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (byContradiction q140) q269 :); have q271 := (RankCircuits.Mist.Rule.bridge_nn q6 q28 true q156 q270 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q129 (Geo.delta_pos E w pe) q271 :)
                have q274 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q27 q28 rfl q230 q273
                have q275 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q27)) (log q28)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q274)
                have q276 := RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 39 _ 233 rfl rfl) q275
                have q277 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 233 39)) q276 2
                have q278 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 36))) q267 _ q277
                have q279 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q258 _ q278
                have q280 := RankCircuits.Mist.Rule.bridge_lr q6 q28 false q156 (@Iff.mp _ _ q129 (Geo.delta_pos E w pe))
                have q281 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ q98 q280
                have q282 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 41))) q281 2
                have q284 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q27 q22
                have q285 := @Iff.mp (q27 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q27 q22)) q284 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                have q290 := fun (q283 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q22) => have q286 := (RankCircuits.Mist.Rule.bridge_nn q27 q22 true q285 q283 :);
                  have q287 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q27 q28 (@Eq.refl ℝ q28) false true (byContradiction q140) q286 :); have q288 := (RankCircuits.Mist.Rule.bridge_nn q6 q28 true q156 q287 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q129 (Geo.delta_pos E w pe) q288 :)
                have q291 := RankCircuits.Tropic.Op.leSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q22 : RankCircuits.Mist.kit.K) :) (((Nat.cast d) : ℝ) :)
                have q292 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast d)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 (@Nat.cast Real instNatCast d))) q291 d1
                have q293 := RankCircuits.Mist.Rule.bridge_lr q22 (Nat.cast d) false q292 q290
                have q294 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ (@RankCircuits.Tropic.spot_intro _ q29 42 _ 233 rfl rfl) q293
                have q295 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 42))) q294 4
                have q296 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q282 _ q295
                have q297 := RankCircuits.Tropic.Op.eqSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q4 : ℝ) :) (((Nat.cast d) : ℝ) :)
                have q299 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q22)
                have q300 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 47 _ 233 rfl rfl) _ _ q72 _ _ q106 q299
                have q301 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q300) 4
                have q302 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q102 2) _ q301
                have q303 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q29 _ q95 _ (@RankCircuits.Tropic.Lin.rzPlus _ q29 _ q96 _ q97)) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q302 _ q119)
                have q304 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ q69) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q90 _ q303)
                have q305 := RankCircuits.Tropic.Lin.ofZero _ _ true q23 _ q304
                have q306 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q305 _ q126
                have q307 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q306 _ q186
                have q308 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q307 _ (@RankCircuits.Tropic.Lin.plus _ q29 _ q23 _ q208 _ (@RankCircuits.Tropic.Lin.plus _ q29 _ q23 _ q217 _ q220))
                have q309 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q277 _ q282
                have q310 := RankCircuits.Tropic.Op.eqSub RankCircuits.Mist.kit q4 q22
                have q316 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q24 q22
                have q317 := @Iff.mp (Model.rho E.toModel w (Packet.α (packet F hj)) ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q24 q22)) q316 (@And.left _ _
                  (@And.right _ _ (@Model.rho_basic _ w _)))
                have q318 := RankCircuits.Mist.Rule.bridge_lr q24 q22 false q317 q263
                have q319 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ (@RankCircuits.Tropic.spot_intro _ q29 45 _ 233 rfl rfl) q318
                have q320 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 45))) q319 2
                have q325 := fun (q321 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q27) => have q322 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (byContradiction q140) q321 :);
                  have q323 := (RankCircuits.Mist.Rule.bridge_nn q6 q28 true q156 q322 :); (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q129 (Geo.delta_pos E w pe) q323 :)
                have q326 := RankCircuits.Mist.Rule.bridge_lr q27 q22 false q285 q325
                have q327 := RankCircuits.Tropic.Lin.ofGood _ _ true q23 true _ _ q115 q326
                have q328 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 46))) q327 2
                have q329 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q320 _ q328
                have q332 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q242 _ q249
                have q333 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 233 34)) q257 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 36))) q267
                have q334 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q332 _ q333
                have q338 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q22 q20
                have q342 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q4 q8 1 rfl
                have q343 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (@Iff.mpr _ _ (@RankCircuits.Tropic.Step.pow_odd _ q3 q7 1 rfl _) (byContradiction q140)) q342
                have q344 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q2 q11 rfl true false
                have q345 := Iff.mpr q344 (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ _))
                have q346 := RankCircuits.Tropic.Step.prod_sign _ _ _ q12 q176 false _ q343 q345
                have q350 := fun (q347 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q14) => have q348 := (Iff.mp q191 (RankCircuits.Tropic.Step.sign_cover _ _ q347) :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q190 (Geo.delta_pos E w ae) q348 :)
                have q351 := RankCircuits.Tropic.Step.prod_sign _ _ _ q15 q188 false _ q346 (byContradiction q350)
                have q352 := RankCircuits.Tropic.Step.prod_sign _ _ _ q18 q199 false _ q351 (byContradiction q146)
                have q353 := RankCircuits.Tropic.Step.prod_sign _ q2 _ q20 rfl false false (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ _)) q352
                have q355 := fun (q341 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q20) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q18 q20 rfl q213 q204 (RankCircuits.Tropic.Step.sign_zero _ _ q353 q341)
                have q368 := fun (q1 : (¬1 ≤ q2 * (q3 ^ 3 * q4 ^ 2 / q2 / q5 / q6) :)) => have q340 := (fun (q337 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q20)) =>
                  have q339 := (@Iff.mpr (1 ≤ q2 * (q3 ^ 3 * q4 ^ 2 / q2 / q5 / q6) :) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q22 q20)) q338 q337 :); (q1 q339 :) :);
                  have q356 := (RankCircuits.Mist.Rule.bridge_s q22 q20 false q340 q355 :); have q358 := (fun (q298 : ¬(q4 = Nat.cast d ∧ ¬RankCircuits.Mist.Ultra (World.v w))) => have q311 := (And.left (@RankCircuits.Tropic.Op.orElim _ _
                  (@World.loss_cases w _) q298) :); have q312 := (@Iff.mp (q4 = 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q22)) q310 q311 :);
                  have q313 := (RankCircuits.Mist.Rule.bridge_l q4 q22 false (RankCircuits.Tropic.Step.of_zero _ _ false q312) q290 :); have q314 := (RankCircuits.Tropic.Lin.ofGood _ _ true q23 false _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 47 _ 233 rfl rfl) q313 :); have q315 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 233 47)) q314 4 :);
                  have q330 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q315 _ q329 :); have q331 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q309 _ q330 :); have q335 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q334 _ q331 :);
                  have q336 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q308 _ q335 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q29 true q23 true (RankCircuits.Tropic.Pack.spot (Nat.pow 233 26)) q70
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 0)) 1) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 1)) 3))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 3)) 2))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 2))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 4))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 4)))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 9)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 10))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 10)))) 2))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 13))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 9)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 13))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 15))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 16))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 15)))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 19)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 9)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 20))))) 2)) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 22)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 20)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 23))))) 2))))) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 24))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 25))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 23)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 26)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 25))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 1))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 29)))) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 30)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 29))))) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 32)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 14)))) 3)) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 33)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 34)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 35)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 33)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 36)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 35))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 28)))) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 37))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 38)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 39)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 38))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 41)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 40)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 19)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 47)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 3))))) 4)) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 45)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 28)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 46)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 37)))) 2)))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 9)) 6)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 5))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 11))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 21))) 2)) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 24))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 27))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 30)) 3)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 32))) 3)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 34))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 36))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 39)) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 41))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 233 47)) 4) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 45))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 46))) 2)))))) q336 1 (@RankCircuits.Tropic.checked _ q29 _ 233 rfl rfl) q356 :) :); have q359 := (@Iff.mp _
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 (@Nat.cast Real instNatCast d))) q297 (And.left (byContradiction q358)) :);
                  have q360 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log (Nat.cast d))) false (RankCircuits.Mist.Rule.bridge_eq _ _ q359) :);
                  have q361 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 44 _ 233 rfl rfl) q360 :); have q362 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 233 44)) q361 4 :); have q363 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q362 _ q329 :); have q364 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q296 _ q363 :);
                  have q365 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q279 _ q364 :); have q366 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q246 _ q365 :);
                  (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q29 true q23 true (RankCircuits.Tropic.Pack.spot (Nat.pow 233 26)) (@RankCircuits.Tropic.spot_intro _ _ 26 _ 233 rfl rfl) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 1)) 3))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 3)) 2))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 2))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 4))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 4)))) 2) (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 8))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 9)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 10))))) 2) (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 12))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 10)))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 9)))) 2) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 12)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 15))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 15)))) 2))) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 18)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 9)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 17)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 20))))) 2))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 21)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 20)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 23))))) 2)))))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 24)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 25))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 23)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 26)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 25)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 29)))) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 30)) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 29))))) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 32)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 14)))) 3)) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 14))) (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 33)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 34))
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 35))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 33)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 36)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 35)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 28)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 37))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 38)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 39)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 40)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 38))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 41)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 19)))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 42)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 43)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27)))) 4) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 44)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 43))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 3))))) 4)) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 233 45)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27)))
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 28)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 46)) (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 37)))) 2)))))) (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 9)) 6)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 5))) 2)
                     (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 11))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 21))) 2))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 24))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 27))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 30)) 3))))) (RankCircuits.Tropic.Pack.plus
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 32))) 3) (RankCircuits.Tropic.Pack.spot
                     (Nat.pow 233 34))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 36))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 39)) 2)))
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 41))) 2) (RankCircuits.Tropic.Pack.times
                     (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 42))) 4)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 233 44)) 4)
                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 233 45))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                     (RankCircuits.Tropic.Pack.spot (Nat.pow 233 46))) 2)))))) q366 1 (@RankCircuits.Tropic.checked _ q29 _ 233 rfl rfl) q356 :)
                exact byContradiction q368)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3
                let q2 := Model.rho E.toModel w (Packet.α (packet F hj))
                let q3 := Geo.slack E w
                let q4 := World.loss w (Nat.cast d)
                let q5 := DFunLike.coe (World.v w) (Nat.cast d)
                let q6 := E.delta w α
                let q7 := E.delta w (F.b + d • P)
                let q8 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q3 3
                let q9 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q4 2
                let q10 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q8 q9
                let q11 := log q10
                let q12 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q10 q5
                let q13 := log q12
                let q14 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q6
                let q15 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q12 q6
                let q16 := log q15
                let q17 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q7
                let q18 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q15 q7
                let q19 := log q18
                let q20 := log q2
                let q21 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q2 q18
                let q22 := log q21
                let q23 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                let q24 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) q22
                let q25 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q2
                let q26 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q6
                let q27 := Model.rho E.toModel w (F.b + d • P)
                let q28 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q27
                let q29 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 217, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                                   (fun h => log q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log q3) fun h => log q9)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                   (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) fun h =>
                                                                                   RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => q11)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5)) fun h => log q5))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log
                                                                                   (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13))))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                                                                   (fun h => q13) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q14) fun h => log q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15
                                                                                   (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                                                   RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) fun h => q16)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => log q17)
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => log q7) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                   (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => q19) fun h => q20)))))
                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q20 q19) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q20 q19) q22) fun h => q22)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27 (fun h => q24)
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (fun h => log q23) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) q20))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) q20) (log q25))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (fun h => log q25) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q25))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q6)) (log q26)) fun h => log q26)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 41 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 38
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 36 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q20 (log q26)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 37 (fun h => log q27) fun h =>
                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q27))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 39 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                  (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q27)) (log q28)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 40 (fun h => log q28) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7)
                  (log q28)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 44 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 42 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q23) (log (Nat.cast d)))
                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 43 (fun h => log (Nat.cast d)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q4))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 45 (fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log (Nat.cast d))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 46 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q27) (log q23)) fun h =>
                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q23)))))) }
                have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 0 (log q8) 217 rfl rfl
                have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 2 (log q9) 217 rfl rfl
                have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 4 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) 217 rfl rfl
                have q33 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9))
                have q34 := RankCircuits.Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33
                have q35 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q34) 2
                have q36 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 3 _ 217 rfl rfl) 1 2 (@RankCircuits.Mist.Rule.log_pow q4 2)) 2) _ q35
                have q37 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ _ 1 _ 217 rfl rfl) 1 3 (@RankCircuits.Mist.Rule.log_pow q3 3)) 2) _ q36
                have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 6 q11 217 rfl rfl
                have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 5 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11) 217 rfl rfl
                have q40 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11
                have q41 := RankCircuits.Tropic.Lin.radd _ _ _ _ q39 _ _ q38 _ _ q32 q40
                have q42 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 7 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 8 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 9 _ 217 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q5)) 2
                have q43 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q41 2) _ q42
                have q44 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 q11 _ q38 _ _ (@RankCircuits.Tropic.spot_intro _ q29 7 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 10 _ 217 rfl rfl) rfl)) 2
                have q45 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 12 q13 217 rfl rfl
                have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log
                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13) 217 rfl rfl
                have q47 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 10 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) 217 rfl rfl
                have q48 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13
                have q49 := RankCircuits.Tropic.Lin.radd _ _ _ _ q46 _ _ q45 _ _ q47 q48
                have q50 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q49 2)
                have q51 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ q50)
                have q52 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 q13 _ q45 _ _ (@RankCircuits.Tropic.spot_intro _ q29 13 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 15 _ 217 rfl rfl) rfl)) 2
                have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 17 q16 217 rfl rfl
                have q54 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) 217 rfl rfl
                have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 15 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) 217 rfl rfl
                have q56 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16
                have q57 := RankCircuits.Tropic.Lin.radd _ _ _ _ q54 _ _ q53 _ _ q55 q56
                have q58 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q52 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q57 2)
                have q59 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 13 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 14 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 9 _ 217 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q6)) 2) _ q58
                have q60 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 q16 _ q53 _ _ (@RankCircuits.Tropic.spot_intro _ q29 18 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 20 _ 217 rfl rfl) rfl)) 2
                have q61 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 18 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 19 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 9 _ 217 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q7)) 2) _ q60
                have q62 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 q20 _ (@RankCircuits.Tropic.spot_intro _ q29 23 q20 217 rfl rfl) q19 _
                  (@RankCircuits.Tropic.spot_intro _ q29 22 q19 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 24 _ 217 rfl rfl) rfl)) 2
                have q63 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 22 q19 217 rfl rfl
                have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) 217 rfl rfl
                have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 20 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) 217 rfl rfl
                have q66 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19
                have q67 := RankCircuits.Tropic.Lin.radd _ _ _ _ q64 _ _ q63 _ _ q65 q66
                have q68 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q67 2) _ q62
                have q69 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q61 _ q68)
                have q70 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 27 q24 217 rfl rfl
                have q71 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 26 q22 217 rfl rfl
                have q72 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 28 (log q23) 217 rfl rfl
                have q73 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q23) q22
                have q74 := RankCircuits.Tropic.Lin.radd _ _ _ _ q70 _ _ q71 _ _ q72 q73
                have q75 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q74) 2
                have q76 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ (@RankCircuits.Tropic.Lin.rzTimes _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 1 _ 217 rfl rfl) q20 _
                  (@RankCircuits.Tropic.spot_intro _ q29 23 q20 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 29 _ 217 rfl rfl) rfl) 3)
                have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 25 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q20 q19) q22) 217 rfl rfl
                have q78 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 24 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q20 q19) 217 rfl rfl
                have q79 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q20 q19) q22
                have q80 := RankCircuits.Tropic.Lin.radd _ _ _ _ q77 _ _ q71 _ _ q78 q79
                have q81 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q80 2) _ q76
                have q82 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 30 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 31 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 29 _ 217 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 3
                have q83 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 14 (log q6) 217 rfl rfl
                have q84 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 32 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q25)) 217 rfl rfl
                have q85 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 31 (log q25) 217 rfl rfl
                have q86 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log q25)
                have q87 := RankCircuits.Tropic.Lin.radd _ _ _ _ q84 _ _ q85 _ _ q83 q86
                have q88 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q82 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q87 3)
                have q89 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 1 _ 217 rfl rfl) _ _ q83 _ _ (@RankCircuits.Tropic.spot_intro _ q29 33 _ 217 rfl rfl) rfl) _
                  (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 34 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 35 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 33 _ 217 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _)))
                have q90 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q81 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q88 _ q89)
                have q91 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 23 q20 217 rfl rfl
                have q92 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 36 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q20 (log q26)) 217 rfl rfl
                have q93 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 35 (log q26) 217 rfl rfl
                have q94 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q20 (log q26)
                have q95 := RankCircuits.Tropic.Lin.radd _ _ _ _ q92 _ _ q93 _ _ q91 q94
                have q96 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 1 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 37 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 38 _ 217 rfl rfl) rfl) 2
                have q97 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q29 _ (@RankCircuits.Tropic.Lin.radd _ q29 _ _ (@RankCircuits.Tropic.spot_intro _ q29 39 _ 217 rfl rfl) _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 40 _ 217 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q29 38 _ 217 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 2
                have q98 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 41 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q28)) 217 rfl rfl
                have q99 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 40 (log q28) 217 rfl rfl
                have q100 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 19 (log q7) 217 rfl rfl
                have q101 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q7) (log q28)
                have q102 := RankCircuits.Tropic.Lin.radd _ _ _ _ q98 _ _ q99 _ _ q100 q101
                have q103 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q97 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q102 2)
                have q104 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q95 _ q96) _ q103
                have q105 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 43 (log (Nat.cast d)) 217 rfl rfl
                have q106 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q23) (log (Nat.cast d))
                have q107 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 42 _ 217 rfl rfl) _ _ q105 _ _ q72 q106
                have q108 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 3 (log q4) 217 rfl rfl
                have q109 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 8 (log q5) 217 rfl rfl
                have q110 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q5) (log q4)
                have q111 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 44 _ 217 rfl rfl) _ _ q108 _ _ q109 q110
                have q112 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q107 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q111 2)
                have q113 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log (Nat.cast d))
                have q114 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 45 _ 217 rfl rfl) _ _ q105 _ _ q108 q113
                have q115 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q114) 2
                have q116 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 46 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q27) (log q23)) 217 rfl rfl
                have q117 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 37 (log q27) 217 rfl rfl
                have q118 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q27) (log q23)
                have q119 := RankCircuits.Tropic.Lin.radd _ _ _ _ q116 _ _ q72 _ _ q117 q118
                have q120 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q115 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q119 2)
                have q121 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q104 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q112 _ q120)
                have q122 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ q69) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q90 _ q121)
                have q123 := RankCircuits.Tropic.Lin.ofZero _ _ true q24 _ q122
                have q124 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q29 9 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 217 rfl rfl
                have q125 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                have q126 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q124 (RankCircuits.Tropic.Step.of_zero _ _ false q125)
                have q127 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)) q126 6
                have q128 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q123 _ q127
                have q130 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q7
                let q133 := Model.rho E.toModel w P
                have q134 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q133 q23
                have q135 := @Iff.mp (q133 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q133 q23)) q134 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                have q137 := fun (q132 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q23) => RankCircuits.Mist.Rule.bridge_np q133 q23 true q135 q132 (@And.left _ _ (@Model.rho_basic _ w P))
                have q138 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q23 q3
                have q139 := @Iff.mp (1 ≤ q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 q3)) q138 (And.left (Geo.slack_basic E w))
                have q141 := fun (q131 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) => RankCircuits.Mist.Rule.bridge_np q23 q3 true q139 q131 (byContradiction q137)
                have q142 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q7 q17 rfl true false
                have q144 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q7 q17 rfl true true
                have q147 := fun (q143 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q17) => have q145 := (Iff.mp q144 (RankCircuits.Tropic.Step.sign_cover _ _ q143) :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q130 (Geo.delta_pos E w pe) q145 :)
                let q148 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q7
                have q149 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q3 q8 1 rfl true
                have q152 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q27 q148
                have q153 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q27 q148)) q152 (@And.right _ _ (@Geo.delta_compare E w _))
                have q156 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q7 q28
                have q157 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q28)) q156 (@And.left _ _ (@Geo.delta_compare E w _))
                have q160 := fun (q129 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) => have q150 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q8 true q129 :);
                  have q151 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q148 (@Eq.refl ℝ q148) _ _ (Iff.mp q149 q150) (Iff.mp q142 (byContradiction q147)) :); have q154 := (RankCircuits.Mist.Rule.bridge_nn q27 q148 true q153 q151 :);
                  have q155 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q27 q28 (@Eq.refl ℝ q28) false true (byContradiction q141) q154 :); have q158 := (RankCircuits.Mist.Rule.bridge_nn q7 q28 true q157 q155 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q130 (Geo.delta_pos E w pe) q158 :)
                have q162 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q5
                have q163 := @NeZero.ne _ _ _ (@NeZero.charZero _ _ qi3 _ Complex.instCharZero)
                have q164 := @AbsoluteValue.pos _ ℝ _ semiring partialOrder (World.v w) _ q163
                have q165 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q4 q9 1 rfl
                have q168 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q4
                have q169 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q4)) q168 le
                have q172 := fun (q161 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => have q166 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) q165 q161 :); have q167 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q4 true q166 :);
                  have q170 := (RankCircuits.Mist.Rule.bridge_nn q5 q4 true q169 q167 :); (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q162 q164 q170 :)
                have q173 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) q160 q172
                have q174 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q8) (log q9)) q11) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q173)
                have q175 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q39 q174
                have q176 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5))) q175 2
                have q177 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q10 q5
                have q179 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5) rfl true true
                have q182 := fun (q178 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5)) => have q180 := (Iff.mp q179 (RankCircuits.Tropic.Step.of_zero _ _ true q178) :);
                  (@Iff.mp (0 < q5) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q162 q164 q180 :)
                have q183 := RankCircuits.Tropic.Step.prod_nz _ q10 _ q12 q177 q173 q182
                have q184 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q11 (log
                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5))) q13) true (RankCircuits.Mist.Rule.log_mul _ _ _ q177 q183)
                have q185 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q46 q184
                have q186 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11))) q185 2
                have q187 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q176 _ q186
                have q188 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q128 _ q187
                have q189 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q12 q6
                have q191 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q6
                have q192 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q14 rfl true true
                have q195 := fun (q190 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q14) => have q193 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true q190 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q191 (Geo.delta_pos E w ae) (Iff.mp q192 q193) :)
                have q196 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q12 q14 q15 q189 q183 q195
                have q197 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q13 (log q14)) q16) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q189 q196)
                have q198 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q54 q197
                have q199 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16))) q198 2
                have q200 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q15 q7
                have q204 := fun (q201 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q17) => have q202 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q17 true q201 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q130 (Geo.delta_pos E w pe) (Iff.mp q144 q202) :)
                have q205 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q15 q17 q18 q200 q196 q204
                have q206 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q16 (log q17)) q19) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ q200 q205)
                have q207 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q64 q206
                have q208 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 21))) q207 2
                have q209 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q199 _ q208
                have q213 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q25
                have q214 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q25)) q213 (@And.left _ _ (@Geo.delta_compare E w _))
                have q217 := fun (q210 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q211 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q210 :);
                  have q212 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (byContradiction q141) q211 :); have q215 := (RankCircuits.Mist.Rule.bridge_nn q6 q25 true q214 q212 :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q191 (Geo.delta_pos E w ae) q215 :)
                have q218 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q18 q21 rfl q217 q205
                have q219 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q20 q19) q22) true
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q218)
                have q220 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q77 q219
                have q221 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25))) q220 2
                have q222 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q23) true log_one
                have q223 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ q72 q222
                have q224 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) q223 2
                have q226 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit q3 q8 2 rfl
                have q234 := fun (q225 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q227 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8)
                  (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) q226 q225 :); have q228 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q8 true q227 :);
                  have q229 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q148 rfl _ _ (Iff.mp q149 q228) (Iff.mp q142 (byContradiction q147)) :); have q230 := (RankCircuits.Mist.Rule.bridge_nn q27 q148 true q153 q229 :);
                  have q231 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q27 q28 (@Eq.refl ℝ q28) false true (byContradiction q141) q230 :); have q232 := (RankCircuits.Mist.Rule.bridge_nn q7 q28 true q157 q231 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q130 (Geo.delta_pos E w pe) q232 :)
                have q235 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q2 q25 rfl q234 q217
                have q236 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) q20) (log q25)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q235)
                have q237 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 30 _ 217 rfl rfl) q236
                have q238 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30)) q237 3
                have q239 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q224 _ q238
                have q240 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q221 _ q239
                have q241 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q209 _ q240
                have q242 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q188 _ q241
                have q243 := RankCircuits.Mist.Rule.bridge_lr q6 q25 false q214 (@Iff.mp _ _ q191 (Geo.delta_pos E w ae))
                have q244 := RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _ q84 q243
                have q245 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 32))) q244 3
                have q247 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q6 q14 rfl false false
                have q250 := fun (q246 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6) => have q248 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true (Iff.mpr q247 q246) :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q191 (Geo.delta_pos E w ae) (Iff.mp q192 q248) :)
                have q251 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q6 q26 rfl q234 q250
                have q252 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q6)) (log q26)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q251)
                have q253 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 34 _ 217 rfl rfl) q252
                have q254 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q245 (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)) q253
                have q259 := fun (q255 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q256 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (byContradiction q141) q255 :);
                  have q257 := (RankCircuits.Mist.Rule.bridge_nn q6 q25 true q214 q256 :); (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q191 (Geo.delta_pos E w ae) q257 :)
                have q260 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q26
                have q261 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q26)) q260 (@And.right _ _ (@Geo.delta_compare E w _))
                have q262 := RankCircuits.Mist.Rule.bridge_lr q2 q26 false q261 q259
                have q263 := RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _ q92 q262
                have q269 := fun (q264 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q27) => have q265 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q27 true q264 :);
                  have q266 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (byContradiction q141) q265 :); have q267 := (RankCircuits.Mist.Rule.bridge_nn q7 q28 true q157 q266 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q130 (Geo.delta_pos E w pe) q267 :)
                have q270 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q27 q28 rfl q234 q269
                have q271 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q27)) (log q28)) false
                  (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q270)
                have q272 := RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 39 _ 217 rfl rfl) q271
                have q273 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) q272 2
                have q274 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36))) q263 _ q273
                have q275 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q254 _ q274
                have q276 := RankCircuits.Mist.Rule.bridge_lr q7 q28 false q157 (@Iff.mp _ _ q130 (Geo.delta_pos E w pe))
                have q277 := RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _ q98 q276
                have q278 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41))) q277 2
                have q280 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q27 q23
                have q281 := @Iff.mp (q27 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q27 q23)) q280 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                have q286 := fun (q279 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q23) => have q282 := (RankCircuits.Mist.Rule.bridge_nn q27 q23 true q281 q279 :);
                  have q283 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q27 q28 (@Eq.refl ℝ q28) false true (byContradiction q141) q282 :); have q284 := (RankCircuits.Mist.Rule.bridge_nn q7 q28 true q157 q283 :);
                  (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q130 (Geo.delta_pos E w pe) q284 :)
                have q287 := RankCircuits.Tropic.Op.leSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q23 : RankCircuits.Mist.kit.K) :) (((Nat.cast d) : ℝ) :)
                have q288 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast d)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 (@Nat.cast Real instNatCast d))) q287 d1
                have q289 := RankCircuits.Mist.Rule.bridge_lr q23 (Nat.cast d) false q288 q286
                have q290 := RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _ (@RankCircuits.Tropic.spot_intro _ q29 42 _ 217 rfl rfl) q289
                have q291 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 42))) q290 2
                have q292 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q278 _ q291
                have q293 := RankCircuits.Mist.Rule.bridge_lr q5 q4 false q169 (@Iff.mp _ _ q162 q164)
                have q294 := RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _ (@RankCircuits.Tropic.spot_intro _ q29 44 _ 217 rfl rfl) q293
                have q295 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44))) q294 2
                have q296 := RankCircuits.Tropic.Op.eqSub ((RankCircuits.Mist.kit : RankCircuits.Tropic.Kit) :) ((q4 : ℝ) :) (((Nat.cast d) : ℝ) :)
                have q298 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q23)
                have q299 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 47 _ 217 rfl rfl) _ _ q72 _ _ q108 q298
                have q300 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q299) 2
                have q301 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q300 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q119 2)
                have q302 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q29 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q102 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q111 2)) _ q301
                have q303 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzPlus _ q29 _ q95 _ (@RankCircuits.Tropic.Lin.rzPlus _ q29 _ q96 _ q97)) _ q302
                have q304 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ q69) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q90 _ q303)
                have q305 := RankCircuits.Tropic.Lin.ofZero _ _ true q24 _ q304
                have q306 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q305 _ q127
                have q307 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q306 _ q187
                have q308 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q307 _ (@RankCircuits.Tropic.Lin.plus _ q29 _ q24 _ q209 _ (@RankCircuits.Tropic.Lin.plus _ q29 _ q24 _ q221 _ q224))
                have q309 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q273 _ q278
                have q310 := RankCircuits.Tropic.Op.eqSub RankCircuits.Mist.kit q4 q23
                have q320 := fun (q316 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q27) => have q317 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (byContradiction q141) q316 :);
                  have q318 := (RankCircuits.Mist.Rule.bridge_nn q7 q28 true q157 q317 :); (@Iff.mp (0 < q7) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) q130 (Geo.delta_pos E w pe) q318 :)
                have q321 := RankCircuits.Mist.Rule.bridge_lr q27 q23 false q281 q320
                have q322 := RankCircuits.Tropic.Lin.ofGood _ _ true q24 true _ _ q116 q321
                have q323 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46))) q322 2
                have q327 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q238 _ q245
                have q328 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)) q253 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36))) q263
                have q329 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q327 _ q328
                have q333 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q23 q21
                have q337 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q4 q9 1 rfl
                have q338 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (@Iff.mpr _ _ (@RankCircuits.Tropic.Step.pow_odd _ q3 q8 1 rfl _) (byContradiction q141)) q337
                have q339 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5) rfl true false
                have q340 := Iff.mpr q339 (@And.left _ _ (@RankCircuits.Mist.Abs.basic _ _ _ _))
                have q341 := RankCircuits.Tropic.Step.prod_sign _ _ _ q12 q177 false _ q338 q340
                have q345 := fun (q342 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q14) => have q343 := (Iff.mp q192 (RankCircuits.Tropic.Step.sign_cover _ _ q342) :);
                  (@Iff.mp (0 < q6) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) q191 (Geo.delta_pos E w ae) q343 :)
                have q346 := RankCircuits.Tropic.Step.prod_sign _ _ _ q15 q189 false _ q341 (byContradiction q345)
                have q347 := RankCircuits.Tropic.Step.prod_sign _ _ _ q18 q200 false _ q346 (byContradiction q147)
                have q348 := Model.rho_basic E.toModel w (Packet.α (packet F hj))
                have q349 := RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q2 q18 q21 (@Eq.refl ℝ q21) false false (And.left q348) q347
                have q351 := fun (q336 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q21) => RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q2 q18 q21 rfl q217 q205 (RankCircuits.Tropic.Step.sign_zero _ _ q349 q336)
                have q365 := fun (q1 : (¬1 ≤ q2 * (q3 ^ 3 * q4 ^ 2 / q5 / q6 / q7) :)) => have q335 := (fun (q332 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 q21)) =>
                  have q334 := (@Iff.mpr (1 ≤ q2 * (q3 ^ 3 * q4 ^ 2 / q5 / q6 / q7) :) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q23 q21)) q333 q332 :); (q1 q334 :) :);
                  have q352 := (RankCircuits.Mist.Rule.bridge_s q23 q21 false q335 q351 :); have q354 := (fun (q297 : ¬(q4 = Nat.cast d ∧ ¬RankCircuits.Mist.Ultra (World.v w))) => have q311 := (And.left (@RankCircuits.Tropic.Op.orElim _ _
                  (@World.loss_cases w _) q297) :); have q312 := (@Iff.mp (q4 = 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q23)) q310 q311 :);
                  have q313 := (RankCircuits.Mist.Rule.bridge_l q4 q23 false (RankCircuits.Tropic.Step.of_zero _ _ false q312) q286 :); have q314 := (RankCircuits.Tropic.Lin.ofGood _ _ true q24 false _ _
                  (@RankCircuits.Tropic.spot_intro _ q29 47 _ 217 rfl rfl) q313 :); have q315 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 47)) q314 2 :);
                  have q324 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q315 _ q323 :); have q325 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q295 _ q324 :); have q326 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q309 _ q325 :);
                  have q330 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q329 _ q326 :); have q331 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q308 _ q330 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q29 true q24 true
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27)) q70 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) 3))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 3)) 2))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 0))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 6))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11))
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10)))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15))))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15)))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20))))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20)))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23)) (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 22))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24))))) 2))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))))) 2)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29)))) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29))))) 3)
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 32)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 31)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14)))) 3)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33))))))))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35)))
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38)))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 19)))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 8)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 47)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37)))) 2))))))
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)) 6)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 5))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                  (Nat.pow 217 21))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25))) 2) (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30)) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 32))) 3)) (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                  (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41))) 2))
                  (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                  (RankCircuits.Tropic.Pack.spot (Nat.pow 217 47)) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46))) 2)))))) q331 1
                  (@RankCircuits.Tropic.checked _ q29 _ 217 rfl rfl) q352 :) :); have q355 := (@Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4
                  (@Nat.cast Real instNatCast d))) q296 (And.left (byContradiction q354)) :); have q356 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log
                  (Nat.cast d))) false (RankCircuits.Mist.Rule.bridge_eq _ _ q355) :); have q357 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@RankCircuits.Tropic.spot_intro _ q29 45 _ 217 rfl rfl) q356 :);
                  have q358 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 217 45)) q357 2 :); have q359 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q358 _ q323 :);
                  have q360 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q295 _ q359 :); have q361 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q292 _ q360 :); have q362 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q275 _ q361 :);
                  have q363 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q242 _ q362 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q29 true q24 true (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27))
                                                                                          (@RankCircuits.Tropic.spot_intro _ _ 27 _ 217 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 1)) 3))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 3)) 2))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 2))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4))))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 4)))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2)) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 7))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 10)))) 2)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 13))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15))))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 15)))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 18)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 19))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 17))
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20))))) 2))
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 22))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 20)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 22)))
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24))))) 2))))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26)))
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 24)))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 27))
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 26))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28))))) 2)
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1))
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29)))) 3)))
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 29))))) 3) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 32)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 14)))) 3)) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33)))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 35))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 33)))))))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 35))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 23)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 39)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 38))))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 40))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 19)))) 2))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 42)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 43))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 28)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 44)) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))) (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 8)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 45)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 43))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 3))))) 2) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46)) (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 37)))) 2)))))) (RankCircuits.Tropic.Pack.times
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 9)) 6)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 5))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 11))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 21))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 25))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 28))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 30)) 3))))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 32))) 3) (RankCircuits.Tropic.Pack.spot (Nat.pow 217 34))) (RankCircuits.Tropic.Pack.plus
                                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 36))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 39)) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 217 41))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 42))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                          (Nat.pow 217 44))) 2) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 217 45)) 2)
                                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 217 46))) 2)))))) q363 1
                                                                                          (@RankCircuits.Tropic.checked _ q29 _ 217 rfl rfl) q352 :)
                exact byContradiction q365))

include hj in
lemma stem_tag :
    Tag (F.stem P j) (j * (650 * allowanceBase E d P)) := by
  obtain ⟨f,hf,eq,h⟩ := hp.fees hj
  refine ⟨_,(hf.const_mul 650).const_mul j,
    fun w => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (one_le_exp_iff.mp (h w).one)), by rw [asum_const_mul,asum_const_mul,eq], ?_⟩
  intro w x y
  simpa [hp.stem_copy hj x y, ← exp_nat_mul] using (h w).bound x y

lemma forward_tag (a : Option (Arc E K)) :
    ∃ c : ℝ, ∀ {j}, Dyad j → ∀ k,
      Tag (F.forward P a j k) (((j+k:ℕ):ℝ) * c) := by
  obtain ⟨g,hg,hg0,r⟩ := Postage.extract (Postage.funded a)
  refine ⟨650 * (allowanceBase E d P + asum g), ?_⟩
  intro j hj k
  obtain ⟨f,hf,eq,h⟩ := hp.fees hj
  have f0 w := one_le_exp_iff.mp (h w).one
  have g0 w := one_le_exp_iff.mp ((E.one_le_slack w).trans (hg0 w))
  refine ⟨_,((hf.add hg).const_mul 650).const_mul ((j+k:ℕ):ℝ), fun w =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (f0 w) (g0 w))),
    by rw [asum_const_mul,asum_const_mul,asum_add,eq], ?_⟩
  intro w i i'
  rw [hp.forward_copy a hj k i i',Jet.flat_coeff]
  split
  · have b := (h w).mono (exp_le_exp.mpr (le_add_of_nonneg_right (g0 w)))
    let x : Stamp E := ⟨w,_,b.slack⟩
    have rx : x.Funded a := r x (exp_le_exp.mpr (le_add_of_nonneg_left (f0 w)))
    have hf' := b.function i.1 i'.1
    rw [← pow_mul] at hf'
    rw [spray,Packet.transfer_eq _ b.clear,show (650:ℝ) = ((650:ℕ):ℝ) by norm_num,
      exp_nat_mul, exp_nat_mul, ← pow_mul]
    exact (rx hf' _).inc (by omega)
  · rw [map_zero]; exact exp_nonneg _

end Fixture.Site
end OAI.NumberTheory.ShaFiniteness.Jets
