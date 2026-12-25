-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Dual

/-!
## Uniform local column bounds

The cost covers geometric constants, `d` and `1/d`, the nonzero Abel obstruction,
and the distance from the poles at the requested argument. Coefficient growth
is exponential only in jet orders; no loss scales with the number of points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Packet

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter

variable {E : Geo} {w : World} {d j : ℕ} [NeZero d]
  {H : Packet E d j} {P Q : Pt} {M : ℝ}

structure Budget (H : Packet E d j) (w : World) (P : Pt) (M : ℝ) : Prop where
  slack : E.slack w ≤ M
  loss : w.loss d ≤ M
  inv : 1 ≤ w.v (d:ℂ) * M
  alpha : 1 ≤ E.rho w H.α * M
  site : 1 ≤ E.rho w (H.b + d • P) * M

namespace Budget

lemma one (h : H.Budget w P M) : 1 ≤ M := (E.one_le_slack w).trans h.slack

lemma clear (h : H.Budget w P M) : H.Clear P := by
  unfold Clear; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q2 := H.b + d • P
                 have q5 := And.right (And.right (Model.rho_basic E.toModel w q2))
                 let q6 := Model.rho E.toModel w q2
                 let q7 := Tropic.Op.mul Mist.kit q6 M
                 have q10 := fun (q1 : ¬q2 ≠ 0) => have q4 := (fun (q3 : ¬q2 = 0) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q8 := (Tropic.Step.prod_left Mist.kit q6 M q7 rfl (Iff.mpr q5 (Classical.byContradiction q4)) :);
                   have q9 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q7 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@site E d j qi1 H w P M h)) (Tropic.Step.of_zero _ _ true q8) :); (Tropic.Step.pos_one _ q9 :)
                 exact Classical.byContradiction q10)

lemma mono (h : H.Budget w P M) {N} (hle : M ≤ N) : H.Budget w P N :=
  ⟨h.slack.trans hle, h.loss.trans hle, by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            let q2 := DFunLike.coe (World.v w) (Nat.cast d)
                                            let q3 := Real.log q2
                                            let q4 := Tropic.Op.add Mist.kit q3 (Real.log N)
                                            let q5 := Tropic.Op.mul Mist.kit q2 N
                                            let q6 := Real.log q5
                                            let q7 := Tropic.Op.sub Mist.kit q4 q6
                                            let q8 := Tropic.Step.one Mist.kit
                                            let q9 := Tropic.Op.sub Mist.kit (Real.log q8) q6
                                            let q10 := Tropic.Op.add Mist.kit q3 (Real.log M)
                                            let q11 := Tropic.Op.mul Mist.kit q2 M
                                            let q12 := Real.log q11
                                            let q13 := Tropic.Op.sub Mist.kit q10 q12
                                            let q14 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log N)
                                                                                     fun h => q4)) (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q6) fun h => q9))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
                                              (fun h => Real.log q8) (Tropic.fork Mist.kit 7 (fun h => Real.log M) fun h => q10)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 11
                                              (fun h => Tropic.Op.sub Mist.kit (Real.log q8) q12) fun h => Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)))) }
                                            have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q4 27 rfl rfl)
                                              (Tropic.Op.subRow Mist.kit q4 q6)
                                            have q16 := Tropic.spot_intro Mist.kit q14 6 (Real.log q8) 27 rfl rfl
                                            have q17 := Tropic.Lin.radd Mist.kit q14 q9 (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro Mist.kit q14 5 q9 27 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 27 4))
                                              (Tropic.spot_intro Mist.kit q14 4 q6 27 rfl rfl) (Real.log q8) (Tropic.Pack.spot (Nat.pow 27 6)) q16 (Tropic.Op.subRow Mist.kit (Real.log q8) q6)
                                            have q18 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 27 6)))) q17
                                            have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _
                                              (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q18)
                                            have q20 := Tropic.spot_intro Mist.kit q14 7 (Real.log M) 27 rfl rfl
                                            have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q3 27 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q14 8 q10 27 rfl rfl) (@Eq.refl ℝ q10)
                                            have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 9 q13 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 10 q12 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 8 q10 27 rfl rfl)
                                              (Tropic.Op.subRow Mist.kit q10 q12)
                                            have q23 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q22)
                                            have q24 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)) 27 rfl rfl
                                            have q25 := Tropic.spot_intro Mist.kit q14 1 (Real.log N) 27 rfl rfl
                                            have q26 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log N)
                                            have q27 := Tropic.spot_intro Mist.kit q14 11 (Tropic.Op.sub Mist.kit (Real.log q8) q12) 27 rfl rfl
                                            have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro Mist.kit q14 10 q12 27 rfl rfl) _ _ q16 (Tropic.Op.subRow Mist.kit (Real.log q8) q12)
                                            have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q20 q26)
                                            have q30 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q29)
                                            have q35 := fun (q32 : ¬Tropic.Good Mist.kit true false M) => have q33 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                              (Tropic.Step.sign_cover _ _ q32) :); have q34 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@inv E d j qi1 H w P M h)) q33 :); (Tropic.Step.pos_one _ q34 :)
                                            have q38 := fun (q31 : Tropic.Good Mist.kit false false q2) => have q36 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q31) (Classical.byContradiction q35) :);
                                              have q37 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@inv E d j qi1 H w P M h)) q36 :); (Tropic.Step.pos_one _ q37 :)
                                            have q40 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M N)) (Tropic.Op.leSub Mist.kit M N) hle
                                            have q44 := fun (q39 : Tropic.Good Mist.kit false false N) => have q41 := (Mist.Rule.bridge_nn M N true q40 (Tropic.Step.of_zero Mist.kit N true q39) :);
                                              have q42 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q41 :); have q43 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _
                                              (@Tropic.Op.leSub _ q8 q11) (@inv E d j qi1 H w P M h)) q42 :); (Tropic.Step.pos_one _ q43 :)
                                            have q45 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q2 N q5 rfl q38 q44)
                                            have q46 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q14 3 q7 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 true q45)
                                            have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q46
                                            have q51 := fun (q48 : Tropic.Good Mist.kit false false M) => have q49 := (Tropic.Step.prod_sign _ q2 _ q11 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                              (Tropic.Step.of_zero Mist.kit M true q48) :); have q50 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@inv E d j qi1 H w P M h)) q49 :);
                                              (Tropic.Step.pos_one _ q50 :)
                                            have q52 := Tropic.Step.prod_nz Mist.kit q2 M q11 rfl q38 q51
                                            have q53 := Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q52)
                                            have q54 := Tropic.Lin.ofGood Mist.kit q14 true q9 false q13 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro Mist.kit q14 9 q13 27 rfl rfl) q53
                                            have q55 := Mist.Rule.bridge_lr q8 q11 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@inv E d j qi1 H w P M h)) (Tropic.Step.pos_one Mist.kit)
                                            have q59 := fun (q56 : Tropic.Good Mist.kit true true M) => have q57 := (Tropic.Step.prod_sign _ q2 _ q11 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q56 :);
                                              have q58 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@inv E d j qi1 H w P M h)) q57 :); (Tropic.Step.pos_one _ q58 :)
                                            have q60 := Tropic.Lin.ofGood Mist.kit q14 true q9 true (Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)) (Tropic.Pack.spot (Nat.pow 27 12)) q24 (Mist.Rule.bridge_lr M N false q40 q59)
                                            have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q27 q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q60
                                            have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q54 _ q61
                                            have q70 := fun (q66 : ¬Tropic.Good Mist.kit true false N) => have q67 := (Mist.Rule.bridge_nn M N true q40 (Tropic.Step.sign_cover _ _ q66) :);
                                              have q68 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q67 :); have q69 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _
                                              (@Tropic.Op.leSub _ q8 q11) (@inv E d j qi1 H w P M h)) q68 :); (Tropic.Step.pos_one _ q69 :)
                                            have q71 := Tropic.Step.prod_sign _ q2 _ q5 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q70)
                                            have q73 := fun (q65 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit q2 N q5 (@Eq.refl ℝ q5) q38 q44 (Tropic.Step.sign_zero _ _ q71 q65)
                                            have q75 := fun (q1 : ¬1 ≤ q2 * N) => have q64 := (fun (q63 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q8 q5) q63) :);
                                              (Tropic.Lin.finish Mist.kit q14 true q9 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q62) 0 (@Tropic.checked _ q14 _ 27 rfl rfl) (Mist.Rule.bridge_s q8 q5 false q64 q73) :)
                                            exact Classical.byContradiction q75),
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q2 := Model.rho E.toModel w (α H)
        let q3 := Real.log q2
        let q4 := Tropic.Op.add Mist.kit q3 (Real.log N)
        let q5 := Tropic.Op.mul Mist.kit q2 N
        let q6 := Real.log q5
        let q7 := Tropic.Op.sub Mist.kit q4 q6
        let q8 := Tropic.Step.one Mist.kit
        let q9 := Tropic.Op.sub Mist.kit (Real.log q8) q6
        let q10 := Tropic.Op.add Mist.kit q3 (Real.log M)
        let q11 := Tropic.Op.mul Mist.kit q2 M
        let q12 := Real.log q11
        let q13 := Tropic.Op.sub Mist.kit q10 q12
        let q14 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log N) fun h => q4)) (Tropic.fork Mist.kit 3
                                                 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q6) fun h => q9))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q8) (Tropic.fork Mist.kit 7 (fun h => Real.log M)
          fun h => q10)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) q12) fun h => Tropic.Op.sub Mist.kit (Real.log M)
          (Real.log N)))) }
        have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q4 27 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q6)
        have q16 := Tropic.spot_intro Mist.kit q14 6 (Real.log q8) 27 rfl rfl
        have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 5 q9 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q6 27 rfl rfl) _ _ q16 (Tropic.Op.subRow Mist.kit (Real.log q8) q6)
        have q18 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) q17
        have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl)) _
          (Tropic.Lin.rzPlus _ _ _ q15 _ q18)
        have q20 := Tropic.spot_intro Mist.kit q14 7 (Real.log M) 27 rfl rfl
        have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q3 27 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q14 8 q10 27 rfl rfl) (@Eq.refl ℝ q10)
        have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 9 q13 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 10 q12 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 8 q10 27 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
        have q23 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q22)
        have q24 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)) 27 rfl rfl
        have q25 := Tropic.spot_intro Mist.kit q14 1 (Real.log N) 27 rfl rfl
        have q26 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log N)
        have q27 := Tropic.spot_intro Mist.kit q14 11 (Tropic.Op.sub Mist.kit (Real.log q8) q12) 27 rfl rfl
        have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro Mist.kit q14 10 q12 27 rfl rfl) _ _ q16 (Tropic.Op.subRow Mist.kit (Real.log q8) q12)
        have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q20 q26)
        have q30 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q29)
        have q35 := fun (q32 : ¬Tropic.Good Mist.kit true false M) => have q33 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true (@And.left _ _ (@Model.rho_basic _ w _)) (Tropic.Step.sign_cover _ _ q32) :);
          have q34 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@alpha E d j qi1 H w P M h)) q33 :); (Tropic.Step.pos_one _ q34 :)
        have q38 := fun (q31 : Tropic.Good Mist.kit false false q2) => have q36 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q31) (Classical.byContradiction q35) :);
          have q37 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@alpha E d j qi1 H w P M h)) q36 :); (Tropic.Step.pos_one _ q37 :)
        have q40 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M N)) (Tropic.Op.leSub Mist.kit M N) hle
        have q44 := fun (q39 : Tropic.Good Mist.kit false false N) => have q41 := (Mist.Rule.bridge_nn M N true q40 (Tropic.Step.of_zero Mist.kit N true q39) :); have q42 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true
          (@And.left _ _ (@Model.rho_basic _ w _)) q41 :); have q43 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@alpha E d j qi1 H w P M h)) q42 :); (Tropic.Step.pos_one _ q43 :)
        have q45 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q2 N q5 rfl q38 q44)
        have q46 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q14 3 q7 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 true q45)
        have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q46
        have q51 := fun (q48 : Tropic.Good Mist.kit false false M) => have q49 := (Tropic.Step.prod_sign Mist.kit q2 M q11 (@Eq.refl ℝ q11) false true (And.left (Model.rho_basic E.toModel w (α H)))
          (Tropic.Step.of_zero Mist.kit M true q48) :); have q50 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@alpha E d j qi1 H w P M h)) q49 :); (Tropic.Step.pos_one _ q50 :)
        have q52 := Tropic.Step.prod_nz Mist.kit q2 M q11 rfl q38 q51
        have q53 := Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q52)
        have q54 := Tropic.Lin.ofGood Mist.kit q14 true q9 false q13 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro Mist.kit q14 9 q13 27 rfl rfl) q53
        have q55 := Mist.Rule.bridge_lr q8 q11 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@alpha E d j qi1 H w P M h)) (Tropic.Step.pos_one Mist.kit)
        have q59 := fun (q56 : Tropic.Good Mist.kit true true M) => have q57 := (Tropic.Step.prod_sign Mist.kit q2 M q11 (@Eq.refl ℝ q11) false true (And.left (Model.rho_basic E.toModel w (α H))) q56 :);
          have q58 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@alpha E d j qi1 H w P M h)) q57 :); (Tropic.Step.pos_one _ q58 :)
        have q60 := Tropic.Lin.ofGood Mist.kit q14 true q9 true (Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)) (Tropic.Pack.spot (Nat.pow 27 12)) q24 (Mist.Rule.bridge_lr M N false q40 q59)
        have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q27 q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q60
        have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q54 _ q61
        have q70 := fun (q66 : ¬Tropic.Good Mist.kit true false N) => have q67 := (Mist.Rule.bridge_nn M N true q40 (Tropic.Step.sign_cover _ _ q66) :); have q68 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true (And.left
          (Model.rho_basic E.toModel w (α H))) q67 :); have q69 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@alpha E d j qi1 H w P M h)) q68 :); (Tropic.Step.pos_one _ q69 :)
        have q71 := Tropic.Step.prod_sign Mist.kit q2 N q5 (@Eq.refl ℝ q5) false false (And.left (Model.rho_basic E.toModel w (α H))) (Classical.byContradiction q70)
        have q73 := fun (q65 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit q2 N q5 (@Eq.refl ℝ q5) q38 q44 (Tropic.Step.sign_zero _ _ q71 q65)
        have q75 := fun (q1 : ¬1 ≤ q2 * N) => have q64 := (fun (q63 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q8 q5) q63) :);
          (Tropic.Lin.finish Mist.kit q14 true q9 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4)))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 27 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q62) 0 (@Tropic.checked _ q14 _ 27 rfl rfl)
             (Mist.Rule.bridge_s q8 q5 false q64 q73) :)
        exact Classical.byContradiction q75), by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  let q2 := Model.rho E.toModel w (H.b + d • P)
                                                  let q3 := Real.log q2
                                                  let q4 := Tropic.Op.add Mist.kit q3 (Real.log N)
                                                  let q5 := Tropic.Op.mul Mist.kit q2 N
                                                  let q6 := Real.log q5
                                                  let q7 := Tropic.Op.sub Mist.kit q4 q6
                                                  let q8 := Tropic.Step.one Mist.kit
                                                  let q9 := Tropic.Op.sub Mist.kit (Real.log q8) q6
                                                  let q10 := Tropic.Op.add Mist.kit q3 (Real.log M)
                                                  let q11 := Tropic.Op.mul Mist.kit q2 M
                                                  let q12 := Real.log q11
                                                  let q13 := Tropic.Op.sub Mist.kit q10 q12
                                                  let q14 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log N)
                                                                                           fun h => q4)) (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q6) fun h => q9))) (Tropic.fork Mist.kit 8
                                                    (Tropic.fork Mist.kit 6 (fun h => Real.log q8) (Tropic.fork Mist.kit 7 (fun h => Real.log M) fun h => q10)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q13) fun h => q12)
                                                    (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) q12) fun h => Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)))) }
                                                  have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q4 27 rfl rfl)
                                                    (Tropic.Op.subRow Mist.kit q4 q6)
                                                  have q16 := Tropic.spot_intro Mist.kit q14 6 (Real.log q8) 27 rfl rfl
                                                  have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 5 q9 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q6 27 rfl rfl) _ _ q16 (Tropic.Op.subRow Mist.kit (Real.log q8) q6)
                                                  have q18 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 27 6)))) q17
                                                  have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _
                                                    (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q18)
                                                  have q20 := Tropic.spot_intro Mist.kit q14 7 (Real.log M) 27 rfl rfl
                                                  have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q3 27 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q14 8 q10 27 rfl rfl) (@Eq.refl ℝ q10)
                                                  have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 9 q13 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 10 q12 27 rfl rfl) _ _
                                                    (Tropic.spot_intro Mist.kit q14 8 q10 27 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
                                                  have q23 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q22)
                                                  have q24 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)) 27 rfl rfl
                                                  have q25 := Tropic.spot_intro Mist.kit q14 1 (Real.log N) 27 rfl rfl
                                                  have q26 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log N)
                                                  have q27 := Tropic.spot_intro Mist.kit q14 11 (Tropic.Op.sub Mist.kit (Real.log q8) q12) 27 rfl rfl
                                                  have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro Mist.kit q14 10 q12 27 rfl rfl) _ _ q16 (Tropic.Op.subRow Mist.kit (Real.log q8) q12)
                                                  have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q20 q26)
                                                  have q30 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q29)
                                                  have q35 := fun (q32 : ¬Tropic.Good Mist.kit true false M) => have q33 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true (@And.left _ _ (@Model.rho_basic _ w _))
                                                    (Tropic.Step.sign_cover _ _ q32) :); have q34 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@site E d j qi1 H w P M h)) q33 :);
                                                    (Tropic.Step.pos_one _ q34 :)
                                                  have q38 := fun (q31 : Tropic.Good Mist.kit false false q2) => have q36 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q31)
                                                    (Classical.byContradiction q35) :); have q37 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@site E d j qi1 H w P M h)) q36 :); (Tropic.Step.pos_one _ q37 :)
                                                  have q40 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M N)) (Tropic.Op.leSub Mist.kit M N) hle
                                                  have q44 := fun (q39 : Tropic.Good Mist.kit false false N) => have q41 := (Mist.Rule.bridge_nn M N true q40 (Tropic.Step.of_zero Mist.kit N true q39) :);
                                                    have q42 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true (@And.left _ _ (@Model.rho_basic _ w _)) q41 :); have q43 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _
                                                    (@Tropic.Op.leSub _ q8 q11) (@site E d j qi1 H w P M h)) q42 :); (Tropic.Step.pos_one _ q43 :)
                                                  have q45 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q2 N q5 rfl q38 q44)
                                                  have q46 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q14 3 q7 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 true q45)
                                                  have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q46
                                                  have q49 := And.left (Model.rho_basic E.toModel w (H.b + d • P))
                                                  have q52 := fun (q48 : Tropic.Good Mist.kit false false M) => have q50 := (Tropic.Step.prod_sign Mist.kit q2 M q11 (@Eq.refl ℝ q11) false true q49
                                                    (Tropic.Step.of_zero Mist.kit M true q48) :); have q51 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@site E d j qi1 H w P M h)) q50 :);
                                                    (Tropic.Step.pos_one _ q51 :)
                                                  have q53 := Tropic.Step.prod_nz Mist.kit q2 M q11 rfl q38 q52
                                                  have q54 := Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q53)
                                                  have q55 := Tropic.Lin.ofGood Mist.kit q14 true q9 false q13 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro Mist.kit q14 9 q13 27 rfl rfl) q54
                                                  have q56 := Mist.Rule.bridge_lr q8 q11 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@site E d j qi1 H w P M h)) (Tropic.Step.pos_one Mist.kit)
                                                  have q60 := fun (q57 : Tropic.Good Mist.kit true true M) => have q58 := (Tropic.Step.prod_sign Mist.kit q2 M q11 (@Eq.refl ℝ q11) false true q49 q57 :);
                                                    have q59 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11) (@site E d j qi1 H w P M h)) q58 :); (Tropic.Step.pos_one _ q59 :)
                                                  have q61 := Tropic.Lin.ofGood Mist.kit q14 true q9 true (Tropic.Op.sub Mist.kit (Real.log M) (Real.log N)) (Tropic.Pack.spot (Nat.pow 27 12)) q24 (Mist.Rule.bridge_lr M N false q40 q60)
                                                  have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q27 q56) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 27 12))) q61
                                                  have q63 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q55 _ q62
                                                  have q71 := fun (q67 : ¬Tropic.Good Mist.kit true false N) => have q68 := (Mist.Rule.bridge_nn M N true q40 (Tropic.Step.sign_cover _ _ q67) :);
                                                    have q69 := (Tropic.Step.prod_sign Mist.kit q2 M q11 rfl false true q49 q68 :); have q70 := (Mist.Rule.bridge_nn q8 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q11)
                                                    (@site E d j qi1 H w P M h)) q69 :); (Tropic.Step.pos_one _ q70 :)
                                                  have q72 := Tropic.Step.prod_sign Mist.kit q2 N q5 (@Eq.refl ℝ q5) false false q49 (Classical.byContradiction q71)
                                                  have q74 := fun (q66 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit q2 N q5 (@Eq.refl ℝ q5) q38 q44 (Tropic.Step.sign_zero _ _ q72 q66)
                                                  have q76 := fun (q1 : ¬1 ≤ q2 * N) => have q65 := (fun (q64 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q8 q5) q64) :);
                                                    (Tropic.Lin.finish Mist.kit q14 true q9 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 27 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q63) 0 (@Tropic.checked _ q14 _ 27 rfl rfl)
                                                       (Mist.Rule.bridge_s q8 q5 false q65 q74) :)
                                                  exact Classical.byContradiction q76)⟩

lemma grid (h : H.Budget w P M) (t : Grid d) : H.Budget w (P+t.val) M :=
  { h with site := by simpa [smul_add, t.val_killed] using h.site }

lemma near (h : H.Budget w P M) (hq : E.rho w (Q-P) * M ^ 4 < 1) :
    H.Budget w Q (M ^ 2) := by
  refine { h.mono (show M ≤ M ^ 2 by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      let q2 : ℝ := Tropic.Op.pow Mist.kit M 2
                                      have q3 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q2)
                                      let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log M) (Real.log q2)
                                      let q5 : ℝ := Tropic.Step.one Mist.kit
                                      let q6 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log M) (Tropic.fork Mist.kit 2 (fun h => q4)
                                        (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log M)) fun h => Real.log q5)) }
                                      have q7 := Tropic.spot_intro Mist.kit q6 0 (Real.log q2) 13 rfl rfl
                                      have q8 := Tropic.spot_intro Mist.kit q6 1 (Real.log M) 13 rfl rfl
                                      have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 2 q4 13 rfl rfl) _ _ q7 _ _ q8 q3
                                      have q10 := Tropic.spot_intro Mist.kit q6 3 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log M)) 13 rfl rfl
                                      have q11 := Tropic.spot_intro Mist.kit q6 4 (Real.log q5) 13 rfl rfl
                                      have q12 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log M)
                                      have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q8 _ _ q11 q12)
                                      have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) 1 2 (@Mist.Rule.log_pow M 2)) _ q13
                                      have q15 := Tropic.Step.of_zero Mist.kit (Real.log q5) false Real.log_one
                                      have q16 := Tropic.Lin.ofGood Mist.kit q6 true q4 false (Real.log q5) (Tropic.Pack.spot (Nat.pow 13 4)) q11 q15
                                      have q17 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 M)) (Tropic.Op.leSub Mist.kit q5 M) (@one _ _ _ _ qi1 _ _ _ h)
                                      have q18 := Mist.Rule.bridge_lr q5 M false q17 (Tropic.Step.pos_one Mist.kit)
                                      have q19 := Tropic.Lin.ofGood Mist.kit q6 true q4 true (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log M)) (Tropic.Pack.spot (Nat.pow 13 3)) q10 q18
                                      have q20 := Tropic.Lin.plus Mist.kit q6 true q4 (Tropic.Pack.spot (Nat.pow 13 4)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q19
                                      have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q14) _ q20
                                      have q31 := fun (q1 : (¬M ≤ M ^ 2 :)) => have q24 := (fun (q22 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q2)) => have q23 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                        (Tropic.Op.sub Mist.kit M q2)) (Tropic.Op.leSub Mist.kit M q2) q22 :); (q1 q23 :) :); have q29 := (fun (q25 : Tropic.Good Mist.kit true true q2) => have q26 := (Tropic.Step.sign_zero _ _
                                        (Tropic.Step.pow_even Mist.kit M q2 1 rfl) q25 :); have q27 := (@Iff.mp (Tropic.Good Mist.kit false false q2) (Tropic.Good Mist.kit false false M)
                                        (Tropic.Step.pow_zero_link Mist.kit M q2 1 rfl) q26 :); (Mist.Rule.bridge_pn M q2 false q24 (Tropic.Step.pow_even Mist.kit M q2 1 rfl) (Tropic.Step.of_zero Mist.kit M true q27) :) :);
                                        (Tropic.Lin.finish Mist.kit q6 true q4 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 13 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                           (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 13 3))))) q21 0 (@Tropic.checked _ q6 _ 13 rfl rfl) (Mist.Rule.bridge_s M q2 false q24 q29) :)
                                      exact Classical.byContradiction q31)) with site := ?_ }
  have s := h.site
  rw [show H.b + d • P = H.b + d • Q - d • (Q-P) by rw [smul_sub]; abel] at s
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Model.rho E.toModel w (H.b + d • Q)
   let q3 : ℝ := Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit M 2)
   let q4 := Real.log q3
   let q5 : ℝ := Tropic.Step.one Mist.kit
   let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q5) q4
   let q7 := Model.rho E.toModel w (H.b + d • Q - d • (Q - P))
   let q8 : ℝ := Tropic.Op.mul Mist.kit q7 M
   let q9 := Geo.slack E w
   let q10 := Model.rho E.toModel w (d • (Q - P))
   let q11 : ℝ := Tropic.Op.sup Mist.kit q2 q10
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := World.loss w 2
   let q14 : ℝ := Tropic.Op.mul Mist.kit q13 q11
   let q15 := Model.rho E.toModel w (Q - P)
   let q16 : ℝ := Tropic.Op.mul Mist.kit q15 (Tropic.Op.pow Mist.kit M 4)
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.sub Mist.kit (Real.log q5) q17
   let q19 := World.loss w (Nat.cast d)
   let q20 : ℝ := Tropic.Op.mul Mist.kit q19 q15
   let q21 : (Tropic.Basis Mist.kit) := { base := 81, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h =>
                                            Real.log M) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7
                                            (fun h => Real.log q5) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) (Real.log q8)) (Tropic.fork Mist.kit 11 (fun h => Real.log q8) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q5) (Real.log q8)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log M)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q11) (Real.log q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q11) (Tropic.fork Mist.kit 17 (fun h => Real.log q13) fun h => Tropic.Op.add Mist.kit (Real.log q13) (Real.log q11))))))
                                            (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log q11))
     (Real.log q14)) fun h => Real.log q14) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q14)) fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q9))) (Tropic.fork Mist.kit 24
     (Tropic.fork Mist.kit 23 (fun h => Real.log (Tropic.Op.pow Mist.kit M 4)) fun h => Real.log q15) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log (Tropic.Op.pow Mist.kit M 4))) (Tropic.fork Mist.kit 26
     (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log (Tropic.Op.pow Mist.kit M 4))) q17) fun h => q17)))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => q18) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q19) (Real.log M)) (Tropic.fork Mist.kit 30 (fun h => Real.log q19) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Real.log q11)
     (Real.log q10)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q15)) (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q15)) (Real.log q20)) (Tropic.fork Mist.kit 36 (fun h => Real.log q20) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q20)))))) }
   have q22 := Tropic.spot_intro Mist.kit q21 2 (Real.log q2) 81 rfl rfl
   have q23 := Tropic.spot_intro Mist.kit q21 0 (Real.log (Tropic.Op.pow Mist.kit M 2)) 81 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit q21 3 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) 81 rfl rfl
   have q25 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2)))
   have q26 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 q25)
   have q27 := Tropic.spot_intro Mist.kit q21 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q4) 81 rfl rfl
   have q28 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q4
   have q29 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro Mist.kit q21 5 q4 81 rfl rfl) _ _ q24 q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 81 rfl rfl) 1 2 (@Mist.Rule.log_pow M 2)) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q29)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 8 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 1 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 9 _ 81 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q21 _
     (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 10 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 11 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 9 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q32 := Tropic.spot_intro Mist.kit q21 7 (Real.log q5) 81 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 6 q6 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 5 q4 81 rfl rfl) _ _ q32 (Tropic.Op.subRow Mist.kit (Real.log q5) q4)
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ q31
   have q35 := Tropic.spot_intro Mist.kit q21 12 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q8)) 81 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit q21 11 (Real.log q8) 81 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q8)
   have q38 := Tropic.spot_intro Mist.kit q21 13 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log M)) 81 rfl rfl
   have q39 := Tropic.spot_intro Mist.kit q21 1 (Real.log M) 81 rfl rfl
   have q40 := Tropic.spot_intro Mist.kit q21 14 (Real.log q9) 81 rfl rfl
   have q41 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log M)
   have q42 := Tropic.spot_intro Mist.kit q21 15 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q2)) 81 rfl rfl
   have q43 := Tropic.spot_intro Mist.kit q21 16 (Real.log q11) 81 rfl rfl
   have q44 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q2)
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q39 _ _ q40 q41) _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q22 _ _ q43 q44)
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q32 q37) _ q45
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 17 _ 81 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro _ q21 18 _ 81 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q21 _ (@Tropic.Lin.radd _ q21 _ _
     (@Tropic.spot_intro _ q21 19 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 20 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 18 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q48 := Tropic.spot_intro Mist.kit q21 21 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q14)) 81 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit q21 20 (Real.log q14) 81 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit q21 8 (Real.log q7) 81 rfl rfl
   have q51 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q14)
   have q52 := Tropic.spot_intro Mist.kit q21 17 (Real.log q13) 81 rfl rfl
   have q53 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q9)
   have q54 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q21 22 _ 81 rfl rfl) _ _ q40 _ _ q52 q53
   have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q50 q51) _ q54
   have q56 := Tropic.Lin.rzPlus _ _ _ q46 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q55)
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q34) _ q56
   have q62 := fun (q59 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q16)) => have q60 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q16)) (Tropic.Op.leSub Mist.kit q5 q16) q59 :);
     (@Iff.mp (q15 * M ^ 4 < 1 :) _ (Tropic.Op.ltNot Mist.kit q16 q5) hq q60 :)
   have q63 := Tropic.Step.pow_even Mist.kit M (Tropic.Op.pow Mist.kit M 4) 2 rfl
   have q64 := Tropic.Step.prod_sign Mist.kit q15 (Tropic.Op.pow Mist.kit M 4) q16 rfl false false (@And.left _ _ (@Model.rho_basic _ w _)) q63
   have q66 := Mist.Rule.bridge_nn q11 q10 false (Tropic.Op.maxY Mist.kit q2 q10) (@And.left _ _ (@Model.rho_basic _ w _))
   have q68 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q14)) (Tropic.Op.leSub Mist.kit q7 q14) (@And.left _ _ (@Model.rho_sub_rules _ w _ _))
   let q72 := Model.rho E.toModel w P
   have q73 := @Iff.mp (q72 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q72 q5)) (Tropic.Op.leSub Mist.kit q72 q5) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q75 := fun (q71 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q72 q5 true q73 q71 (@And.left _ _ (@Model.rho_basic _ w P))
   have q76 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q9)) (Tropic.Op.leSub Mist.kit q5 q9) (And.left (Geo.slack_basic E w))
   have q78 := fun (q70 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q5 q9 true q76 q70 (Classical.byContradiction q75)
   have q79 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 M)) (Tropic.Op.leSub Mist.kit q9 M) (@slack _ _ _ qi1 _ _ _ _ h)
   have q81 := fun (q69 : ¬Tropic.Good Mist.kit true false M) => Mist.Rule.bridge_np q9 M true q79 q69 (Classical.byContradiction q78)
   have q83 := @Iff.mp (1 ≤ q7 * M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q8)) (Tropic.Op.leSub Mist.kit q5 q8) s
   have q85 := fun (q65 : ¬Tropic.Good Mist.kit true false q13) => have q67 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 rfl true false (Tropic.Step.sign_cover _ _ q65) q66 :); have q82 := (Tropic.Step.prod_sign Mist.kit q7 M q8
     (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q67) (Classical.byContradiction q81) :); (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q82) :)
   have q87 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q21 _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 10 _ 81 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro _ q21 9 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _))) 2
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q21 _ (@Tropic.Lin.radd _ q21 _ _ q50 _ _ q39 _ _ (@Tropic.spot_intro _ q21 9 _ 81 rfl rfl) rfl) 2) _ q87
   have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.rzPlus _ q21 _ (@Tropic.Lin.rzTimes _ q21 _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q32 q37) 2) _ (@Tropic.Lin.rscale _ q21 _ _
     (@Tropic.spot_intro _ q21 23 _ 81 rfl rfl) _ _ q39 1 4 (@Mist.Rule.log_pow M 4)))
   have q90 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 24 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 23 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 25 _ 81 rfl rfl) rfl)
   have q91 := Tropic.spot_intro Mist.kit q21 26 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log (Tropic.Op.pow Mist.kit M 4))) q17) 81 rfl rfl
   have q92 := Tropic.spot_intro Mist.kit q21 25 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log (Tropic.Op.pow Mist.kit M 4))) 81 rfl rfl
   have q93 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log (Tropic.Op.pow Mist.kit M 4))) q17
   have q94 := Tropic.Lin.radd _ _ _ _ q91 _ _ (Tropic.spot_intro Mist.kit q21 27 q17 81 rfl rfl) _ _ q92 q93
   have q95 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 28 q18 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 27 q17 81 rfl rfl) _ _ q32 (Tropic.Op.subRow Mist.kit (Real.log q5) q17)
   have q96 := Tropic.spot_intro Mist.kit q21 30 (Real.log q19) 81 rfl rfl
   have q97 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log M)
   have q98 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q21 29 _ 81 rfl rfl) _ _ q39 _ _ q96 q97
   have q99 := Tropic.Lin.rzPlus _ _ _ q98 _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q39 _ _ q40 q41)
   have q100 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q95) _ q99
   have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q90 _ q94) _ q100
   have q102 := Tropic.spot_intro Mist.kit q21 31 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) 81 rfl rfl
   have q103 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q5)
   have q104 := Tropic.Lin.radd _ _ _ _ q102 _ _ q32 _ _ q50 q103
   have q105 := Tropic.spot_intro Mist.kit q21 32 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q10)) 81 rfl rfl
   have q106 := Tropic.spot_intro Mist.kit q21 33 (Real.log q10) 81 rfl rfl
   have q107 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q10)
   have q108 := Tropic.Lin.radd _ _ _ _ q105 _ _ q106 _ _ q43 q107
   have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q104 _ q108) _ q47
   have q110 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 35 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 36 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 34 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q111 := Tropic.spot_intro Mist.kit q21 37 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q20)) 81 rfl rfl
   have q112 := Tropic.spot_intro Mist.kit q21 36 (Real.log q20) 81 rfl rfl
   have q113 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q20)
   have q114 := Tropic.Lin.radd _ _ _ _ q111 _ _ q112 _ _ q106 q113
   have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q21 _ _ q96 _ _ (@Tropic.spot_intro _ q21 24 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q21 34 _ 81 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q110 _ q114)
   have q116 := Tropic.Lin.rzPlus _ _ _ q109 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q115)
   have q117 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q89 _ q101) _ q116
   have q121 := fun (q118 : Tropic.Good Mist.kit false false q7) => have q119 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Tropic.Step.of_zero Mist.kit q7 true q118) (Classical.byContradiction q81) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q119) :)
   have q125 := fun (q122 : Tropic.Good Mist.kit false false M) => have q123 := (Mist.Rule.bridge_nn q9 M true q79 (Tropic.Step.of_zero Mist.kit M true q122) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q9 true q76 q123) :)
   have q126 := Tropic.Step.prod_nz Mist.kit q7 M q8 rfl q121 q125
   have q127 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) (Real.log q8)) false (Mist.Rule.log_mul _ _ _ rfl q126)
   have q128 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q21 10 _ 81 rfl rfl) q127
   have q129 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 10)) q128 2
   have q130 := Mist.Rule.bridge_lr q5 q8 false q83 (Mist.Rule.bridge_pn q5 q16 false q62 q64)
   have q131 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12))) (Tropic.Lin.ofGood _ _ true q18 true _ _ q35 q130) 2
   have q132 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q117) _ (Tropic.Lin.plus _ _ _ _ _ q129 _ q131)
   have q136 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q20)) (Tropic.Op.leSub Mist.kit q10 q20) (Model.rho_nsmul E.toModel w d (Q - P))
   have q150 := Tropic.Step.pow_zero_link Mist.kit M (Tropic.Op.pow Mist.kit M 4) 3 rfl
   have q154 := fun (q149 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 4)) => have q151 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 4)) (Tropic.Good Mist.kit false false M) q150 q149 :);
     have q152 := (Mist.Rule.bridge_nn q9 M true q79 (Tropic.Step.of_zero Mist.kit M true q151) :); (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q9 true q76 q152) :)
   have q164 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q19 M)) (Tropic.Op.leSub Mist.kit q19 M) (@loss _ _ _ qi1 _ _ _ _ h)
   have q168 := fun (q166 : Tropic.Good Mist.kit true true q9) => Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q9 true q76 q166)
   have q169 := Tropic.Lin.ofGood _ _ true q18 true _ _ q38 (Mist.Rule.bridge_lr q9 M false q79 q168)
   have q172 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q5)) (Tropic.Op.leSub Mist.kit q7 q5) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q176 := fun (q173 : Tropic.Good Mist.kit true true q7) => have q174 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q173 (Classical.byContradiction q81) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q174) :)
   have q177 := Tropic.Lin.ofGood _ _ true q18 true _ _ q102 (Mist.Rule.bridge_lr q7 q5 false q172 q176)
   have q182 := fun (q178 : Tropic.Good Mist.kit false false q13) => have q179 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 (@Eq.refl ℝ q14) true false (Tropic.Step.of_zero Mist.kit q13 true q178) q66 :);
     have q180 := (Tropic.Step.prod_sign Mist.kit q7 M q8 (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q179) (Classical.byContradiction q81) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q180) :)
   have q187 := fun (q183 : Tropic.Good Mist.kit false false q11) => have q184 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Classical.byContradiction q85) (Tropic.Step.of_zero Mist.kit q11 true q183) :);
     have q185 := (Tropic.Step.prod_sign Mist.kit q7 M q8 (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q184) (Classical.byContradiction q81) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q185) :)
   have q188 := Tropic.Step.prod_nz Mist.kit q13 q11 q14 rfl q182 q187
   have q189 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log q11)) (Real.log q14)) false (Mist.Rule.log_mul _ _ _ rfl q188)
   have q190 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q21 19 _ 81 rfl rfl) q189
   have q199 := fun (q195 : Tropic.Good Mist.kit true true q13) => have q196 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 (@Eq.refl ℝ q14) true false q195 q66 :); have q197 := (Tropic.Step.prod_sign Mist.kit q7 M q8
     (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q196) (Classical.byContradiction q81) :); (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q197) :)
   have q200 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q9)) (Tropic.Op.leSub Mist.kit q13 q9) (And.right (Geo.slack_basic E w))
   have q201 := Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q21 22 _ 81 rfl rfl) (Mist.Rule.bridge_lr q13 q9 false q200 q199)
   have q202 := Tropic.Lin.ofGood _ _ true q18 true _ _ q48 (Mist.Rule.bridge_lr q7 q14 false q68 q176)
   have q203 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 21))) q202 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 22))) q201
   have q227 := fun (q86 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q11 q2)) => have q137 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q2 q10 q86) :); have q142 := (fun
     (q134 : ¬Tropic.Good Mist.kit true false q19) => have q135 := (Tropic.Step.prod_sign Mist.kit q19 q15 q20 rfl true false (Tropic.Step.sign_cover _ _ q134) (@And.left _ _ (@Model.rho_basic _ w _)) :);
     have q138 := (Mist.Rule.bridge_nn q11 q10 true q137 (Mist.Rule.bridge_nn q10 q20 true q136 q135) :); have q139 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 (@Eq.refl ℝ q14) false true (Classical.byContradiction q85) q138 :);
     have q140 := (Tropic.Step.prod_sign Mist.kit q7 M q8 (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q139) (Classical.byContradiction q81) :); (Mist.Rule.bridge_pn q5 q16 false q62 q64
     (Mist.Rule.bridge_nn q5 q8 true q83 q140) :) :); have q148 := (fun (q133 : Tropic.Good Mist.kit false false q15) => have q143 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Classical.byContradiction q142)
     (Tropic.Step.of_zero Mist.kit q15 true q133) :); have q144 := (Mist.Rule.bridge_nn q11 q10 true q137 (Mist.Rule.bridge_nn q10 q20 true q136 q143) :); have q145 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 (@Eq.refl ℝ q14) false true
     (Classical.byContradiction q85) q144 :); have q146 := (Tropic.Step.prod_sign Mist.kit q7 M q8 (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q145) (Classical.byContradiction q81) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q146) :) :); have q155 := (Tropic.Step.prod_nz Mist.kit q15 (Tropic.Op.pow Mist.kit M 4) q16 (@Eq.refl ℝ q16) q148 q154 :);
     have q156 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log (Tropic.Op.pow Mist.kit M 4))) q17) true (Mist.Rule.log_mul _ _ _ rfl q155) :); have q163 := (fun
     (q157 : Tropic.Good Mist.kit true true q19) => have q158 := (Tropic.Step.prod_sign _ _ q15 q20 (@Eq.refl ℝ q20) _ false q157 (And.left (Model.rho_basic E.toModel w (Q - P))) :); have q159 := (Mist.Rule.bridge_nn q11 q10 true q137
     (Mist.Rule.bridge_nn q10 q20 true q136 q158) :); have q160 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 (@Eq.refl ℝ q14) false true (Classical.byContradiction q85) q159 :); have q161 := (Tropic.Step.prod_sign Mist.kit q7 M q8
     (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q160) (Classical.byContradiction q81) :); (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q161) :) :);
     have q165 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q21 29 _ 81 rfl rfl) (Mist.Rule.bridge_lr q19 M false q164 q163) :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 29))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 13))) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 26))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q91 q156) _ q170 :);
     have q191 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q2 q10 q86) :); have q192 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q10)) true q191 :); have q193 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 32))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q105 q192) (Tropic.Pack.spot (Nat.pow 81 19)) q190 :); have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 31))) q177 _ q193 :); have q210 := (fun (q204 : Tropic.Good Mist.kit false false q19) => have q205 := (Tropic.Step.prod_sign _ _ q15 q20 rfl _ false (Tropic.Step.of_zero Mist.kit q19 true q204) (And.left
     (Model.rho_basic E.toModel w (Q - P))) :); have q206 := (Mist.Rule.bridge_nn q11 q10 true q137 (Mist.Rule.bridge_nn q10 q20 true q136 q205) :); have q207 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 (@Eq.refl ℝ q14) false true
     (Classical.byContradiction q85) q206 :); have q208 := (Tropic.Step.prod_sign Mist.kit q7 M q8 (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q207) (Classical.byContradiction q81) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q208) :) :); have q211 := (Tropic.Step.prod_nz Mist.kit q19 q15 q20 rfl q210 q148 :); have q212 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q15)) (Real.log q20)) false (Mist.Rule.log_mul _ _ _ rfl q211) :); have q213 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q21 35 _ 81 rfl rfl) q212 :); have q218 := (fun
     (q214 : Tropic.Good Mist.kit true true q10) => have q215 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14 (@Eq.refl ℝ q14) false true (Classical.byContradiction q85) (Mist.Rule.bridge_nn q11 q10 true q137 q214) :);
     have q216 := (Tropic.Step.prod_sign Mist.kit q7 M q8 (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q215) (Classical.byContradiction q81) :); (Mist.Rule.bridge_pn q5 q16 false q62 q64
     (Mist.Rule.bridge_nn q5 q8 true q83 q216) :) :); have q219 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q111 (Mist.Rule.bridge_lr q10 q20 false q136 q218) :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 35)) q213
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 37))) q219 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ q194 _ (Tropic.Lin.plus _ _ _ _ _ q203 _ q220) :); have q222 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q132 _ q171) _ q221 :); have q225 := (fun (q223 : Tropic.Good Mist.kit true true q16) => Tropic.Step.prod_nz Mist.kit q15 (Tropic.Op.pow Mist.kit M 4) q16 (@Eq.refl ℝ q16) q148 q154
     (Tropic.Step.sign_zero _ _ q64 q223) :); (Tropic.Lin.finish Mist.kit q21 true q18 true (Tropic.Pack.spot (Nat.pow 81 28)) (Tropic.spot_intro Mist.kit q21 28 q18 81 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 8)) (Tropic.Pack.spot
                                                 (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 9)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 10))
                                                 (Tropic.Pack.spot (Nat.pow 81 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 9))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 12)) (Tropic.Pack.spot (Nat.pow 81 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 23)) 1)
                                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 1)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 24)) (Tropic.Pack.spot (Nat.pow 81 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 26))
                                                 (Tropic.Pack.spot (Nat.pow 81 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 28)) (Tropic.Pack.spot (Nat.pow 81 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 29)) (Tropic.Pack.spot (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 13))
                                                 (Tropic.Pack.spot (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 81 31)) (Tropic.Pack.spot (Nat.pow 81 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 32)) (Tropic.Pack.spot (Nat.pow 81 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 17)) (Tropic.Pack.spot (Nat.pow 81 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 19)) (Tropic.Pack.spot (Nat.pow 81 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 81 21)) (Tropic.Pack.spot (Nat.pow 81 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 22)) (Tropic.Pack.spot (Nat.pow 81 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 30)) (Tropic.Pack.spot (Nat.pow 81 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 81 35)) (Tropic.Pack.spot (Nat.pow 81 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 81 37)) (Tropic.Pack.spot (Nat.pow 81 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 33))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 10)) 2)
                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 26))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 81 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 31)))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 32))) (Tropic.Pack.spot (Nat.pow 81 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 81 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 37))))))) q222 0
                                                 (@Tropic.checked _ q21 _ 81 rfl rfl) (Mist.Rule.bridge_s q5 q16 false q62 q225) :)
   have q228 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q227)
   have q233 := fun (q58 : Tropic.Good Mist.kit false false q2) => have q229 := (Mist.Rule.bridge_nn q11 q2 true q228 (Tropic.Step.of_zero Mist.kit q2 true q58) :); have q230 := (Tropic.Step.prod_sign Mist.kit q13 q11 q14
     (@Eq.refl ℝ q14) false true (Classical.byContradiction q85) q229 :); have q231 := (Tropic.Step.prod_sign Mist.kit q7 M q8 (@Eq.refl ℝ q8) true false (Mist.Rule.bridge_nn q7 q14 true q68 q230) (Classical.byContradiction q81) :);
     (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q8 true q83 q231) :)
   have q235 := Tropic.Step.pow_zero_link Mist.kit M (Tropic.Op.pow Mist.kit M 2) 1 rfl
   have q239 := fun (q234 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 2)) => have q236 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 2)) (Tropic.Good Mist.kit false false M) q235 q234 :);
     have q237 := (Mist.Rule.bridge_nn q9 M true q79 (Tropic.Step.of_zero Mist.kit M true q236) :); (Mist.Rule.bridge_pn q5 q16 false q62 q64 (Mist.Rule.bridge_nn q5 q9 true q76 q237) :)
   have q240 := Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.pow Mist.kit M 2) q3 (@Eq.refl ℝ q3) q233 q239
   have q241 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q4) true (Mist.Rule.log_mul _ _ _ rfl q240)
   have q242 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q57) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q27 q241)
   have q243 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q21 10 _ 81 rfl rfl) q127
   have q244 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 10)) q243 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q35 q130)
   have q245 := Tropic.Lin.ofGood _ _ true q6 true _ _ q38 (Mist.Rule.bridge_lr q9 M false q79 q168)
   have q246 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q227)
   have q247 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q2)) true q246
   have q248 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 13))) q245 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 15))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q42 q247)
   have q249 := Tropic.Lin.ofGood _ _ true q6 true _ _ q48 (Mist.Rule.bridge_lr q7 q14 false q68 q176)
   have q250 := Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q21 22 _ 81 rfl rfl) (Mist.Rule.bridge_lr q13 q9 false q200 q199)
   have q251 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 21))) q249 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 22))) q250
   have q252 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 19)) (@Tropic.Lin.ofGood _ q21 _ q6 _ _ _ (@Tropic.spot_intro _ q21 19 _ 81 rfl rfl) q189) _ q251
   have q253 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q242 _ q244) _ (Tropic.Lin.plus _ _ _ _ _ q248 _ q252)
   have q258 := Tropic.Step.pow_even Mist.kit M (Tropic.Op.pow Mist.kit M 2) 1 rfl
   have q259 := Tropic.Step.prod_sign Mist.kit q2 (Tropic.Op.pow Mist.kit M 2) q3 rfl false false (@And.left _ _ (@Model.rho_basic _ w _)) q258
   have q261 := fun (q257 : Tropic.Good Mist.kit true true q3) => Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.pow Mist.kit M 2) q3 (@Eq.refl ℝ q3) q233 q239 (Tropic.Step.sign_zero _ _ q259 q257)
   have q263 := fun (q1 : (¬1 ≤ q2 * M ^ 2 :)) => have q256 := (fun (q254 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) => have q255 := (@Iff.mpr (1 ≤ q2 * M ^ 2 :) (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.leSub Mist.kit q5 q3) q254 :); (q1 q255 :) :);
     (Tropic.Lin.finish Mist.kit q21 true q6 true (Tropic.Pack.spot (Nat.pow 81 6)) (@Tropic.spot_intro _ _ 6 _ 81 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 81 2)) (Tropic.Pack.spot (Nat.pow 81 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 4)) (Tropic.Pack.spot (Nat.pow 81 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 6)) (Tropic.Pack.spot (Nat.pow 81 5))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 81 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 8)) (Tropic.Pack.spot (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 10)) (Tropic.Pack.spot (Nat.pow 81 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 81 12)) (Tropic.Pack.spot (Nat.pow 81 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 13)) (Tropic.Pack.spot
        (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 15)) (Tropic.Pack.spot (Nat.pow 81 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 81 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 17)) (Tropic.Pack.spot (Nat.pow 81 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 18))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 19)) (Tropic.Pack.spot (Nat.pow 81 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 21)) (Tropic.Pack.spot (Nat.pow 81 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 22)) (Tropic.Pack.spot
        (Nat.pow 81 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 17)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 10)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 81 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 19))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 22))))))) q253 0 (@Tropic.checked _ q21 _ 81 rfl rfl) (Mist.Rule.bridge_s q5 q3 false q256 q261) :)
   exact Classical.byContradiction q263)

/-- A canonical small disk for this budget. -/
def disk (h : H.Budget w P M) : Disk E w :=
  ⟨P, (M^32)⁻¹, by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    have q2 := Tropic.Step.pow_zero_link Mist.kit M (Tropic.Op.pow Mist.kit M 32) 31 rfl
                    have q3 := @Eq.refl ℝ (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 32))
                    have q5 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 32))
                    have q8 := Tropic.Step.pow_even Mist.kit M (Tropic.Op.pow Mist.kit M 32) 16 rfl
                    have q9 := Iff.mpr (Tropic.Step.inv_good _ _ _ q3 true false) q8
                    have q13 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) M
                    have q14 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) M)) q13 (@one _ _ _ _ qi1 _ _ _ h)
                    have q16 := fun (q1 : (¬0 < (M ^ 32)⁻¹ :)) => have q7 := (fun (q4 : ¬Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 32))) => have q6 := (@Iff.mpr (0 < (M ^ 32)⁻¹ :)
                      (¬Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 32))) q5 q4 :); (q1 q6 :) :); have q10 := (Tropic.Step.sign_zero _ _ q9 (Classical.byContradiction q7) :); have q11 := (Iff.mp
                      (Tropic.Step.inv_good _ _ _ q3 false false) q10 :); have q12 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 32)) (Tropic.Good Mist.kit false false M) q2 q11 :); have q15 := (Mist.Rule.bridge_nn
                      (Tropic.Step.one Mist.kit) M true q14 (Tropic.Step.of_zero Mist.kit M true q12) :); (Tropic.Step.pos_one _ q15 :)
                    exact Classical.byContradiction q16), by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1
                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q3 := World.loss w 2
                                                              let q4 := q3 * (M ^ 32)⁻¹
                                                              let q5 : ℝ := Tropic.Op.pow Mist.kit M 32
                                                              let q6 : ℝ := Tropic.Op.inv Mist.kit q5
                                                              let q7 := Real.log q3
                                                              let q8 : ℝ := Tropic.Op.add Mist.kit q7 (Real.log q6)
                                                              let q9 : ℝ := Tropic.Op.mul Mist.kit q3 q6
                                                              let q10 := Real.log q9
                                                              let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
                                                              let q12 : ℝ := Tropic.Step.one Mist.kit
                                                              let q13 : ℝ := Tropic.Op.sub Mist.kit q10 (Real.log q12)
                                                              let q14 := Geo.slack E w
                                                              let q15 := Real.log q14
                                                              let q16 : (Tropic.Basis Mist.kit) := { base := 337, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log M) fun h => Real.log q6)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit)
                                                                                                       fun h => q7) (Tropic.fork Mist.kit 5 (fun h => q8) fun h => q11))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q10)
                                                                (Tropic.fork Mist.kit 8 (fun h => q13) fun h => Real.log q12)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit q15 (Real.log M)) fun h =>
                                                                q15) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12) q15) fun h => Tropic.Op.sub Mist.kit q7 q15))) }
                                                              have q17 := Tropic.spot_intro Mist.kit q16 0 (Real.log q5) 337 rfl rfl
                                                              have q18 := Tropic.spot_intro Mist.kit q16 1 (Real.log M) 337 rfl rfl
                                                              have q19 := Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ (Mist.Rule.log_pow M 32)
                                                              have q20 := Tropic.spot_intro Mist.kit q16 2 (Real.log q6) 337 rfl rfl
                                                              have q21 := Tropic.spot_intro Mist.kit q16 3 (Tropic.Step.zero Mist.kit) 337 rfl rfl
                                                              have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q17 _ _ q21 (Mist.Rule.log_inv q5)
                                                              have q23 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q22)
                                                              have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 4 q7 337 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q16 5 q8 337 rfl rfl) (@Eq.refl ℝ q8)
                                                              have q25 := Tropic.Lin.radd Mist.kit q16 q11 (Tropic.Pack.spot (Nat.pow 337 6)) (Tropic.spot_intro Mist.kit q16 6 q11 337 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 337 7))
                                                                (Tropic.spot_intro Mist.kit q16 7 q10 337 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 337 5)) (Tropic.spot_intro Mist.kit q16 5 q8 337 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
                                                              have q26 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 6)) (Tropic.Pack.spot (Nat.pow 337 7))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 337 5)))) q25
                                                              have q27 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
                                                              have q28 := Tropic.spot_intro Mist.kit q16 9 (Real.log q12) 337 rfl rfl
                                                              have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 8 q13 337 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q16 7 q10 337 rfl rfl)
                                                                (Tropic.Op.subRow Mist.kit q10 (Real.log q12))
                                                              have q30 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 8)) (Tropic.Pack.spot (Nat.pow 337 9))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 337 7)))) q29
                                                              have q31 := Tropic.spot_intro Mist.kit q16 10 (Tropic.Op.sub Mist.kit q15 (Real.log M)) 337 rfl rfl
                                                              have q32 := Tropic.spot_intro Mist.kit q16 11 q15 337 rfl rfl
                                                              have q33 := Tropic.Lin.radd _ _ _ _ q31 _ _ q18 _ _ q32 (Tropic.Op.subRow Mist.kit q15 (Real.log M))
                                                              have q34 := Tropic.Lin.rzTimes Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 10)) (Tropic.Pack.spot (Nat.pow 337 1))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 337 11)))) q33 32
                                                              have q35 := Tropic.spot_intro Mist.kit q16 12 (Tropic.Op.sub Mist.kit (Real.log q12) q15) 337 rfl rfl
                                                              have q36 := Tropic.Lin.radd _ _ _ _ q35 _ _ q32 _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q12) q15)
                                                              have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 13 _ 337 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro Mist.kit q16 4 q7 337 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q15)
                                                              have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q36 31) _ q37
                                                              have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q34) _ q38
                                                              have q40 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q39)
                                                              have q41 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                              have q42 := Tropic.Lin.ofGood Mist.kit q16 true q13 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 337 3)) q21 q41
                                                              let q45 : ℝ := Tropic.Op.sub Mist.kit q9 q12
                                                              have q48 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true false
                                                              have q49 := Iff.mpr q48 (Tropic.Step.pow_even Mist.kit M q5 16 rfl)
                                                              have q54 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) false false
                                                              have q56 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 M)) (Tropic.Op.leSub Mist.kit q14 M) (@slack _ _ _ qi1 _ _ _ _ h)
                                                              have q58 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q14)) (Tropic.Op.leSub Mist.kit q3 q14) (And.right (Geo.slack_basic E w))
                                                              have q66 := Tropic.Step.of_zero Mist.kit (Real.log q12) false Real.log_one
                                                              have q67 := Tropic.Lin.times Mist.kit q16 true q13 (Tropic.Pack.spot (Nat.pow 337 9)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q28 q66) 32
                                                              have q75 := @Iff.mp (1 ≤ q14) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q14)) (Tropic.Op.leSub Mist.kit q12 q14) (And.left (Geo.slack_basic E w))
                                                              have q76 := Mist.Rule.bridge_lr q12 q14 false q75 (Tropic.Step.pos_one Mist.kit)
                                                              have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 12))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q35 q76) 31
                                                              have q80 := Tropic.Step.pos_one Mist.kit
                                                              have q83 := Tropic.spot_intro Mist.kit q16 13 (Tropic.Op.sub Mist.kit q7 q15) 337 rfl rfl
                                                              have q91 := fun (q1 : ¬q4 ≤ 1) => have q47 := (fun (q44 : ¬Tropic.Good Mist.kit true false q45) => have q46 := (@Iff.mpr (q4 ≤ 1) (Tropic.Good Mist.kit true true q45)
                                                                (Tropic.Op.leSub Mist.kit q9 q12) (Tropic.Step.sign_cover _ _ q44) :); (q1 q46 :) :); have q52 := (fun (q43 : Tropic.Good Mist.kit false false q3) =>
                                                                have q50 := (Tropic.Step.prod_sign _ _ _ q9 (@Eq.refl ℝ q9) _ _ (Tropic.Step.of_zero Mist.kit q3 true q43) q49 :); (Mist.Rule.bridge_np q9 q12 false
                                                                (Classical.byContradiction q47) (Tropic.Step.pos_one Mist.kit) q50 :) :); have q61 := (fun (q53 : Tropic.Good Mist.kit false false q6) => have q55 := (@Iff.mp
                                                                (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q5 31 rfl) (Iff.mp q54 q53) :);
                                                                have q57 := (Mist.Rule.bridge_nn q14 M true q56 (Tropic.Step.of_zero Mist.kit M true q55) :); have q59 := (Tropic.Step.prod_sign Mist.kit q3 q6 q9 (@Eq.refl ℝ q9) true false
                                                                (Mist.Rule.bridge_nn q3 q14 true q58 q57) q49 :); (Mist.Rule.bridge_np q9 q12 false (Classical.byContradiction q47) (Tropic.Step.pos_one Mist.kit) q59 :) :);
                                                                have q62 := (Tropic.Step.prod_nz Mist.kit q3 q6 q9 rfl q52 q61 :); have q63 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q62) :);
                                                                have q64 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q16 6 q11 337 rfl rfl) q63 :); have q65 := (Tropic.Lin.plus Mist.kit q16 true q13 (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 337 3))) q42 (Tropic.Pack.spot (Nat.pow 337 6)) q64 :); have q71 := (fun (q68 : Tropic.Good Mist.kit true true q14) =>
                                                                have q69 := (Tropic.Step.prod_sign Mist.kit q3 q6 q9 (@Eq.refl ℝ q9) true false (Mist.Rule.bridge_nn q3 q14 true q58 q68) q49 :); (Mist.Rule.bridge_np q9 q12 false
                                                                (Classical.byContradiction q47) (Tropic.Step.pos_one Mist.kit) q69 :) :); have q72 := (Tropic.Lin.ofGood Mist.kit q16 true q13 true (Tropic.Op.sub Mist.kit q15 (Real.log M))
                                                                (Tropic.Pack.spot (Nat.pow 337 10)) q31 (Mist.Rule.bridge_lr q14 M false q56 q71) :); have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 337 10))) q72 32 :); have q74 := (Tropic.Lin.plus Mist.kit q16 true q13 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 9)) 32) q67 (Tropic.Pack.times
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 10))) 32) q73 :); have q79 := (Classical.byContradiction q47 :); have q82 := (fun (q78 : Tropic.Good Mist.kit true true q3) =>
                                                                have q81 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ q78 q49 :); (Mist.Rule.bridge_np q9 q12 false q79 q80 q81 :) :); have q84 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q83
                                                                (Mist.Rule.bridge_lr q3 q14 false q58 q82) :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 13))) q84 :);
                                                                have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q40 _ q65) _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q85) :); have q89 := (fun
                                                                (q87 : Tropic.Good Mist.kit true true q45) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q9 q12) q87) :);
                                                                (Tropic.Lin.finish Mist.kit q16 true q13 true (Tropic.Pack.spot (Nat.pow 337 8)) (@Tropic.spot_intro _ _ 8 _ 337 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                   (Nat.pow 337 1)) 32))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 2)) (Tropic.Pack.spot (Nat.pow 337 0))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 337 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 4)) (Tropic.Pack.spot (Nat.pow 337 2)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 6)) (Tropic.Pack.spot
                                                                   (Nat.pow 337 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 337 8)) (Tropic.Pack.spot (Nat.pow 337 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 7))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 10)) (Tropic.Pack.spot (Nat.pow 337 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 11)))) 32)) (Tropic.Pack.plus
                                                                   (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 12)) (Tropic.Pack.spot (Nat.pow 337 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 337 9)))) 31) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 13)) (Tropic.Pack.spot (Nat.pow 337 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 337 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 3))) (Tropic.Pack.spot (Nat.pow 337 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 9)) 32) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 10))) 32)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 12))) 31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 13)))))) q86 0 (@Tropic.checked _ q16 _ 337 rfl rfl)
                                                                   (Mist.Rule.bridge_s q9 q12 false q89 q80) :)
                                                              exact Classical.byContradiction q91)⟩

@[simp] lemma center (h : H.Budget w P M) : h.disk.center = P := rfl
@[simp] lemma r (h : H.Budget w P M) : h.disk.r = (M^32)⁻¹ := rfl

lemma tiny (h : H.Budget w P M) : h.disk.Tiny := by
  rw [Disk.Tiny, r]; (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q2 := Geo.slack E w
                      let q3 := (M ^ 32)⁻¹ * q2 ^ 32
                      let q4 : ℝ := Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 32)
                      let q5 : ℝ := Tropic.Op.pow Mist.kit q2 32
                      let q6 : ℝ := Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)
                      let q7 : ℝ := Tropic.Op.mul Mist.kit q4 q5
                      let q8 := Real.log q7
                      let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
                      let q10 : ℝ := Tropic.Step.one Mist.kit
                      let q11 : ℝ := Tropic.Op.sub Mist.kit q8 (Real.log q10)
                      let q12 : (Tropic.Basis Mist.kit) := { base := 211, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit M 32)) (Tropic.fork Mist.kit 1 (fun h =>
                                                               Real.log M) fun h => Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q2)))
                                                               (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => q9) fun h => q8)) (Tropic.fork Mist.kit 9 (fun h => q11) (Tropic.fork Mist.kit 10
                        (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log M)))) }
                      have q13 := Tropic.spot_intro Mist.kit q12 2 (Real.log q4) 211 rfl rfl
                      have q14 := Tropic.spot_intro Mist.kit q12 0 (Real.log (Tropic.Op.pow Mist.kit M 32)) 211 rfl rfl
                      have q15 := Tropic.spot_intro Mist.kit q12 3 (Tropic.Step.zero Mist.kit) 211 rfl rfl
                      have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Mist.Rule.log_inv (Tropic.Op.pow Mist.kit M 32))
                      have q17 := Tropic.spot_intro Mist.kit q12 4 (Real.log q5) 211 rfl rfl
                      have q18 := Tropic.spot_intro Mist.kit q12 5 (Real.log q2) 211 rfl rfl
                      have q19 := Tropic.Lin.rscale Mist.kit q12 (Real.log q5) (Tropic.Pack.spot (Nat.pow 211 4)) q17 (Real.log q2) (Tropic.Pack.spot (Nat.pow 211 5)) q18 1 32 (Mist.Rule.log_pow q2 32)
                      have q20 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 5)) 32))) q19
                      have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q20
                      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 211 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 211 rfl rfl) 1 32 (@Mist.Rule.log_pow M 32)) _ q21
                      have q23 := Tropic.Lin.radd _ _ _ _ q13 _ _ q17 _ _ (Tropic.spot_intro Mist.kit q12 6 q6 211 rfl rfl) rfl
                      have q24 := Tropic.Lin.radd Mist.kit q12 q9 (Tropic.Pack.spot (Nat.pow 211 7)) (Tropic.spot_intro Mist.kit q12 7 q9 211 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 211 8))
                        (Tropic.spot_intro Mist.kit q12 8 q8 211 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 211 6)) (Tropic.spot_intro Mist.kit q12 6 q6 211 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                      have q25 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 7)) (Tropic.Pack.spot (Nat.pow 211 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 6)))) q24
                      have q26 := Tropic.spot_intro Mist.kit q12 10 (Real.log q10) 211 rfl rfl
                      have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 9 q11 211 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro Mist.kit q12 8 q8 211 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q10))
                      have q28 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 9)) (Tropic.Pack.spot (Nat.pow 211 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 8)))) q27
                      have q29 := Tropic.spot_intro Mist.kit q12 11 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log M)) 211 rfl rfl
                      have q30 := Tropic.spot_intro Mist.kit q12 1 (Real.log M) 211 rfl rfl
                      have q31 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log M)
                      have q32 := Tropic.Lin.rzTimes Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 11)) (Tropic.Pack.spot (Nat.pow 211 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 5))))
                        (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q18 q31) 32
                      have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q32)
                      have q34 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q33)
                      have q35 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                      have q36 := Tropic.Lin.plus Mist.kit q12 true q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 211 1)) 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 2)) (Tropic.Pack.spot (Nat.pow 211 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 211 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 5)) 32)))))) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 2)) (Tropic.Pack.spot (Nat.pow 211 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 7)) (Tropic.Pack.spot (Nat.pow 211 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 9)) (Tropic.Pack.spot (Nat.pow 211 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 8))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 211 11)) (Tropic.Pack.spot (Nat.pow 211 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 5)))) 32)))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 3)))
                        (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q15 q35)
                      let q39 : ℝ := Tropic.Op.sub Mist.kit q7 q10
                      have q42 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) true true
                      have q43 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) false false
                      have q49 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) true false
                      have q50 := Tropic.Step.pow_even Mist.kit M (Tropic.Op.pow Mist.kit M 32) 16 rfl
                      have q57 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
                      have q58 := Tropic.Lin.ofGood Mist.kit q12 true q11 false (Real.log q10) (Tropic.Pack.spot (Nat.pow 211 10)) q26 q57
                      have q60 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q2)) (Tropic.Op.leSub Mist.kit q10 q2) (And.left (Geo.slack_basic E w))
                      have q62 := fun (q59 : Tropic.Good Mist.kit true true q2) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q10 q2 true q60 q59)
                      have q63 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 M)) (Tropic.Op.leSub Mist.kit q2 M) (@slack _ _ _ qi1 _ _ _ _ h)
                      have q64 := Tropic.Lin.ofGood Mist.kit q12 true q11 true (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log M)) (Tropic.Pack.spot (Nat.pow 211 11)) q29 (Mist.Rule.bridge_lr q2 M false q63 q62)
                      have q65 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 11))) q64 32
                      have q66 := Tropic.Lin.plus Mist.kit q12 true q11 (Tropic.Pack.spot (Nat.pow 211 10)) q58 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 11))) 32) q65
                      have q73 := fun (q1 : ¬q3 ≤ 1) => have q41 := (fun (q38 : ¬Tropic.Good Mist.kit true false q39) => have q40 := (@Iff.mpr (q3 ≤ 1) (Tropic.Good Mist.kit true true q39) (Tropic.Op.leSub Mist.kit q7 q10)
                        (Tropic.Step.sign_cover _ _ q38) :); (q1 q40 :) :); have q47 := (fun (q37 : Tropic.Good Mist.kit false false q4) => have q44 := (Iff.mpr q42 (Tropic.Step.of_zero _ _ true (Iff.mp q43 q37)) :);
                        have q45 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false q44 (Tropic.Step.pow_even Mist.kit q2 q5 16 rfl) :); (Mist.Rule.bridge_np q7 q10 false (Classical.byContradiction q41) (Tropic.Step.pos_one Mist.kit) q45 :) :);
                        have q53 := (fun (q48 : Tropic.Good Mist.kit false false q5) => have q51 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q7) _ _ (Iff.mpr q49 q50) (Tropic.Step.of_zero Mist.kit q5 true q48) :);
                        (Mist.Rule.bridge_np q7 q10 false (Classical.byContradiction q41) (Tropic.Step.pos_one Mist.kit) q51 :) :); have q54 := (Tropic.Step.prod_nz Mist.kit q4 q5 q7 (@Eq.refl ℝ q7) q47 q53 :);
                        have q55 := (Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q54) :); have q56 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q12 7 q9 211 rfl rfl) q55 :);
                        have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 211 7)) q56 _ q66 :); have q70 := (fun (q68 : Tropic.Good Mist.kit true true q39) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q7 q10) q68) :);
                        have q71 := (Mist.Rule.bridge_s q7 q10 false q70 (Tropic.Step.pos_one Mist.kit) :);
                        (Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot (Nat.pow 211 9)) (@Tropic.spot_intro _ _ 9 _ 211 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 1)) 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 211 2)) (Tropic.Pack.spot (Nat.pow 211 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 211 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 5)) 32)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 2))
                           (Tropic.Pack.spot (Nat.pow 211 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 7)) (Tropic.Pack.spot
                           (Nat.pow 211 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 9)) (Tropic.Pack.spot
                           (Nat.pow 211 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 8))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 11)) (Tropic.Pack.spot (Nat.pow 211 1)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 5)))) 32)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 7)) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 211 10)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 11))) 32)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q67) 0 (@Tropic.checked _ q12 _ 211 rfl rfl) q71 :)
                      exact Classical.byContradiction q73)

lemma of_mem (h : H.Budget w P M) (hq : Q ∈ h.disk) : H.Budget w Q (M^2) := by
  rw [Disk.mem_iff, center, r] at hq
  exact h.near (by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q2 := Model.rho E.toModel w (Q - P)
                    let q3 := q2 * M ^ 4
                    let q4 : ℝ := Tropic.Op.pow Mist.kit M 4
                    let q5 := Real.log q2
                    let q6 : ℝ := Tropic.Op.add Mist.kit q5 (Real.log q4)
                    let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q4
                    let q8 := Real.log q7
                    let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
                    let q10 : ℝ := Tropic.Step.one Mist.kit
                    let q11 : ℝ := Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 32)
                    let q12 := Real.log q11
                    let q13 : ℝ := Tropic.Op.sub Mist.kit q12 q5
                    let q14 : (Tropic.Basis Mist.kit) := { base := 199, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => q5))
                                                             (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
                      (Real.log q10) q8) (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Real.log (Tropic.Op.pow Mist.kit M 32))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q12) fun h => Tropic.Step.zero Mist.kit)
                      (Tropic.fork Mist.kit 11 (fun h => q13) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)))) }
                    have q15 := Tropic.spot_intro Mist.kit q14 0 (Real.log q4) 199 rfl rfl
                    have q16 := Tropic.spot_intro Mist.kit q14 1 (Real.log M) 199 rfl rfl
                    have q17 := Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ (Mist.Rule.log_pow M 4)
                    have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 2 q5 199 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro Mist.kit q14 3 q6 199 rfl rfl) rfl
                    have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                    have q20 := Tropic.Lin.radd Mist.kit q14 q9 (Tropic.Pack.spot (Nat.pow 199 4)) (Tropic.spot_intro Mist.kit q14 4 q9 199 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 199 5)) (Tropic.spot_intro Mist.kit q14 5 q8 199 rfl rfl) q6
                      (Tropic.Pack.spot (Nat.pow 199 3)) (Tropic.spot_intro Mist.kit q14 3 q6 199 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                    have q21 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 4)) (Tropic.Pack.spot (Nat.pow 199 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 3)))) q20
                    have q22 := Tropic.spot_intro Mist.kit q14 7 (Real.log q10) 199 rfl rfl
                    have q23 := Tropic.spot_intro Mist.kit q14 6 (Tropic.Op.sub Mist.kit (Real.log q10) q8) 199 rfl rfl
                    have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q14 5 q8 199 rfl rfl) _ _ q22 (Tropic.Op.subRow Mist.kit (Real.log q10) q8)
                    have q25 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                    have q26 := Tropic.spot_intro Mist.kit q14 8 (Real.log (Tropic.Op.pow Mist.kit M 32)) 199 rfl rfl
                    have q27 := Tropic.Lin.rscale _ _ _ _ q26 _ _ q16 _ _ (Mist.Rule.log_pow M 32)
                    have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 q12 _ (@Tropic.spot_intro _ q14 9 q12 199 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro _ q14 10 _ 199 rfl rfl)
                      (@Mist.Rule.log_inv _)))
                    have q29 := Tropic.spot_intro Mist.kit q14 11 q13 199 rfl rfl
                    have q30 := Tropic.Lin.radd Mist.kit q14 q13 (Tropic.Pack.spot (Nat.pow 199 11)) q29 q5 (Tropic.Pack.spot (Nat.pow 199 2)) (Tropic.spot_intro Mist.kit q14 2 q5 199 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 199 9))
                      (Tropic.spot_intro Mist.kit q14 9 q12 199 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q5)
                    have q31 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 11)) (Tropic.Pack.spot (Nat.pow 199 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 9)))) q30
                    have q32 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) 199 rfl rfl
                    have q33 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log M)
                    have q34 := Tropic.Lin.rzTimes Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 12)) (Tropic.Pack.spot (Nat.pow 199 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 7))))
                      (Tropic.Lin.radd _ _ _ _ q32 _ _ q16 _ _ q22 q33) 28
                    have q35 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q34)
                    have q36 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q35)
                    have q37 := Tropic.spot_intro Mist.kit q14 10 (Tropic.Step.zero Mist.kit) 199 rfl rfl
                    have q38 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                    have q39 := Tropic.Lin.ofGood Mist.kit q14 true q13 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 199 10)) q37 q38
                    let q50 : ℝ := Tropic.Op.sub Mist.kit q11 q2
                    have q52 := fun (q49 : Tropic.Good Mist.kit true true q50) => have q51 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q50) (Tropic.Op.leSub Mist.kit q11 q2) q49 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q2 q11) hq q51 :)
                    have q53 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q11) true true
                    have q54 := Tropic.Step.pow_zero_link Mist.kit M (Tropic.Op.pow Mist.kit M 32) 31 rfl
                    have q58 := fun (q48 : Tropic.Good Mist.kit false false q4) => have q55 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q4 3 rfl) q48 :);
                      have q56 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 32)) (Tropic.Good Mist.kit false false M) q54 q55 :);
                      (Mist.Rule.bridge_pn q11 q2 false q52 (@And.left _ _ (@Model.rho_basic _ w _)) (Iff.mpr q53 (Tropic.Step.of_zero _ _ true q56)) :)
                    have q63 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
                    have q64 := Tropic.Lin.times Mist.kit q14 true q13 (Tropic.Pack.spot (Nat.pow 199 7)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q22 q63) 29
                    have q65 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 M)) (Tropic.Op.leSub Mist.kit q10 M) (@one _ _ _ _ qi1 _ _ _ h)
                    have q66 := Mist.Rule.bridge_lr q10 M false q65 (Tropic.Step.pos_one Mist.kit)
                    have q67 := Tropic.Lin.ofGood Mist.kit q14 true q13 true (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) (Tropic.Pack.spot (Nat.pow 199 12)) q32 q66
                    have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 12))) q67 28
                    have q78 := fun (q1 : ¬q3 < 1) => have q43 := (fun (q41 : ¬Tropic.Op.le Mist.kit q10 q7) => have q42 := (@Iff.mpr (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q7 q10) q41 :); (q1 q42 :) :); have q44 := (@Iff.mp _
                      (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q7)) (Tropic.Op.leSub Mist.kit q10 q7) (Classical.byContradiction q43) :); have q47 := (fun (q40 : Tropic.Good Mist.kit false false q2) =>
                      have q45 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q2 true q40) (Tropic.Step.pow_even Mist.kit M q4 2 rfl) :); (Tropic.Step.pos_one _
                      (Mist.Rule.bridge_nn q10 q7 true q44 q45) :) :); have q59 := (Tropic.Step.prod_nz Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) q47 q58 :); have q60 := (Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q59) :);
                      have q61 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q14 4 q9 199 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus Mist.kit q14 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 10))) q39
                      (Tropic.Pack.spot (Nat.pow 199 4)) q61 :); have q69 := (Mist.Rule.bridge_lr q10 q7 false q44 (Tropic.Step.pos_one Mist.kit) :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 6)))
                      (Tropic.Lin.ofGood _ _ true q13 true _ _ q23 q69) _ q68 :); have q71 := (Tropic.Lin.plus Mist.kit q14 true q13 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 199 7)) 29) q64 (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 199 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 12))) 28)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q62) _ q71 :);
                      have q76 := (fun (q73 : Tropic.Good Mist.kit true true q2) => have q74 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) true false q73 (Tropic.Step.pow_even Mist.kit M q4 2 rfl) :); (Tropic.Step.pos_one _
                      (Mist.Rule.bridge_nn q10 q7 true q44 q74) :) :); (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 199 11)) (@Tropic.spot_intro _ _ 11 _ 199 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 199 0)) 1) (Tropic.Pack.swap
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 199 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 2)) (Tropic.Pack.spot (Nat.pow 199 0)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 4))
                                                                          (Tropic.Pack.spot (Nat.pow 199 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 6))
                                                                          (Tropic.Pack.spot (Nat.pow 199 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                          (Tropic.Pack.spot (Nat.pow 199 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 199 1)) 32))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 9)) (Tropic.Pack.spot (Nat.pow 199 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 10)))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 11)) (Tropic.Pack.spot (Nat.pow 199 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 199 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 199 12)) (Tropic.Pack.spot (Nat.pow 199 1))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 199 7)))) 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 10))) (Tropic.Pack.spot (Nat.pow 199 4))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 199 7)) 29) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 6))) (Tropic.Pack.times
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 199 12))) 28)))) q72 0 (@Tropic.checked _ q14 _ 199 rfl rfl) (Mist.Rule.bridge_s q11 q2 false q52 q76) :)
                    exact Classical.byContradiction q78))

end Budget

namespace Dual

private lemma raise {n k : ℕ} {x : ℝ} (hx : 0 ≤ x) (hle : x ≤ M ^ k) :
    x ^ n ≤ (M ^ n) ^ k := by
  rw [pow_right_comm]
  exact pow_le_pow_left₀ hx hle _

variable (L : H.Dual w P)

set_option maxHeartbeats 4000000 in
lemma reciprocal (h : H.Budget w P M) (hn : d • P ≠ 0) :
    L.c ≤ w.v (coeff L.g P) * (M ^ j) ^ 20 := by
  have hj : (L.g * param E P).Jump P 0 :=
    (L.at_target hn h.clear).mul (jump_param E P)
  suffices hb : w.v ((L.g * param E P)⁻¹.eval P) ≤ (M ^ j) ^ 20 / L.c by
    rw [eval_inv, map_inv₀] at hb
    rw [coeff]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (World.v w) (eval (L.g * param E P) P)
     let q3 := Real.log q2
     let q4 : ℝ := Tropic.Op.pow Mist.kit (M ^ j) 20
     let q5 := Real.log q4
     let q6 : ℝ := Tropic.Op.add Mist.kit q3 q5
     let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q4
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log L.c) q8
     let q11 : ℝ := Tropic.Op.inv Mist.kit q2
     let q12 := Real.log q11
     let q13 : ℝ := Tropic.Op.inv Mist.kit L.c
     let q14 : ℝ := Tropic.Op.add Mist.kit q5 (Real.log q13)
     let q15 : ℝ := Tropic.Op.div Mist.kit q4 L.c
     let q16 := Real.log q15
     let q17 : ℝ := Tropic.Op.sub Mist.kit q14 q16
     let q18 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q6)) (Tropic.fork Mist.kit 4
                                              (Tropic.fork Mist.kit 3 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 5 (fun h => q10) fun h => Real.log L.c))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q12)
       (Tropic.fork Mist.kit 8 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q13)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q14) fun h => q17) (Tropic.fork Mist.kit 12 (fun h => q16) fun h =>
       Tropic.Op.sub Mist.kit q12 q16))) }
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 0 q3 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q6 29 rfl rfl) (@Eq.refl ℝ q6)
     have q20 := Tropic.Lin.radd Mist.kit q18 q9 (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro Mist.kit q18 3 q9 29 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro Mist.kit q18 4 q8 29 rfl rfl) q6 (Tropic.Pack.spot
       (Nat.pow 29 2)) (Tropic.spot_intro Mist.kit q18 2 q6 29 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
     have q22 := Tropic.spot_intro Mist.kit q18 8 (Tropic.Step.zero Mist.kit) 29 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 7 q12 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 0 q3 29 rfl rfl) _ _ q22 (Mist.Rule.log_inv q2)
     have q24 := Tropic.spot_intro Mist.kit q18 6 (Real.log L.c) 29 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 5 q10 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q8 29 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit (Real.log L.c) q8)
     have q26 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) q25
     have q27 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q23)
     have q28 := Tropic.spot_intro Mist.kit q18 9 (Real.log q13) 29 rfl rfl
     have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 1 q5 29 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q18 10 q14 29 rfl rfl) rfl
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 9 _ 29 rfl rfl) _ _ q24 _ _ q22 (@Mist.Rule.log_inv _))) _ q29
     have q31 := Tropic.Lin.radd Mist.kit q18 q17 (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro Mist.kit q18 11 q17 29 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro Mist.kit q18 12 q16 29 rfl rfl) q14
       (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.spot_intro Mist.kit q18 10 q14 29 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
     have q32 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) q31
     have q33 := Tropic.spot_intro Mist.kit q18 13 (Tropic.Op.sub Mist.kit q12 q16) 29 rfl rfl
     have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ (Tropic.spot_intro Mist.kit q18 12 q16 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 7 q12 29 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q16)
     have q35 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34)
     have q36 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q35)
     have q38 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
     have q39 := @AbsoluteValue.pos _ ℝ _ Real.semiring Real.partialOrder (World.v w) _ (Jump.eval_ne hj)
     have q40 := Tropic.Step.inv_good Mist.kit q2 q11 rfl true true
     have q41 := Tropic.Step.inv_good Mist.kit q2 q11 rfl false false
     have q44 := fun (q37 : Tropic.Good Mist.kit false false q2) => have q42 := (Tropic.Step.of_zero Mist.kit q11 true (Iff.mpr q41 q37) :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q38 q39 (Iff.mp q40 q42) :)
     have q47 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) L.c
     have q48 := Tropic.Step.inv_good Mist.kit L.c q13 rfl true true
     have q50 := fun (q46 : ¬Tropic.Good Mist.kit true false q13) => @Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q47 (@pos E _ j qi1 H w P L) (Iff.mp q48 (Tropic.Step.sign_cover _ _ q46))
     have q52 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q15)) (Tropic.Op.leSub Mist.kit q11 q15) hb
     have q55 := fun (q45 : Tropic.Good Mist.kit false false q4) => have q51 := (Tropic.Step.prod_sign _ _ _ q15 (Tropic.Op.divRow Mist.kit q4 L.c) _ _ (Tropic.Step.of_zero Mist.kit q4 true q45) (Classical.byContradiction q50) :);
       have q53 := (Iff.mp q40 (Mist.Rule.bridge_nn q11 q15 true q52 q51) :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q38 q39 q53 :)
     have q56 := Tropic.Step.prod_nz Mist.kit q2 q4 q7 rfl q44 q55
     have q57 := Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q56)
     have q58 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q18 3 q9 29 rfl rfl) q57
     have q59 := Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q58
     have q63 := fun (q60 : Tropic.Good Mist.kit false false q13) => have q61 := (Iff.mp q48 (Tropic.Step.of_zero Mist.kit q13 true q60) :); (@Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q47 (@pos E _ j qi1 H w P L) q61 :)
     have q64 := Tropic.Step.prod_nz Mist.kit q4 q13 q15 (Tropic.Op.divRow Mist.kit q4 L.c) q55 q63
     have q65 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 L.c) q64
     have q66 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q18 11 q17 29 rfl rfl) (Tropic.Step.of_zero Mist.kit q17 false q65)
     have q69 := fun (q67 : Tropic.Good Mist.kit true true q11) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q38 q39 (@Iff.mp _ _ q40 q67)
     have q70 := Tropic.Lin.ofGood _ _ true q10 true _ _ q33 (Mist.Rule.bridge_lr q11 q15 false q52 q69)
     have q71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 11)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q70
     let q73 : ℝ := Tropic.Op.sub Mist.kit L.c q7
     have q81 := fun (q77 : ¬Tropic.Good Mist.kit true false q4) => have q78 := (Tropic.Step.prod_sign _ q4 _ q15 (Tropic.Op.divRow Mist.kit q4 L.c) true _ (Tropic.Step.sign_cover _ _ q77) (Classical.byContradiction q50) :);
       have q79 := (Iff.mp q40 (Mist.Rule.bridge_nn q11 q15 true q52 q78) :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q38 q39 q79 :)
     have q82 := Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q81)
     have q84 := fun (q76 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q2 q4 q7 rfl q44 q55 (Tropic.Step.sign_zero _ _ q82 q76)
     have q86 := fun (q1 : (¬L.c ≤ q2 * (M ^ j) ^ 20 :)) => have q75 := (fun (q72 : Tropic.Good Mist.kit true true q73) => have q74 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q73) (Tropic.Op.leSub Mist.kit L.c q7) q72 :); (q1 q74 :) :);
       (Tropic.Lin.finish Mist.kit q18 true q10 true (Tropic.Pack.spot (Nat.pow 29 5)) (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
          (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13))
          (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q71) 0 (@Tropic.checked _ q18 _ 29 rfl rfl) (Mist.Rule.bridge_s L.c q7 false q75 q84) :)
     exact Classical.byContradiction q86)
  have far X (hx : X ∈ h.disk) : 1 ≤ E.delta w (X-P-H.α) * M^3 := by
    rw [Disk.mem_iff, Budget.center, Budget.r] at hx
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := E.delta w (X - P - α H)
     let q3 := q2 * M ^ 3
     let q4 : ℝ := Tropic.Op.pow Mist.kit M 32
     let q5 : ℝ := Tropic.Op.inv Mist.kit q4
     let q6 := Real.log q5
     let q7 := Model.rho E.toModel w (X - P)
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     let q10 := Model.rho E.toModel w (α H)
     let q11 := Real.log q10
     let q12 : ℝ := Tropic.Op.mul Mist.kit q10 M
     let q13 := Real.log q12
     let q14 : ℝ := Tropic.Step.one Mist.kit
     let q15 := Geo.slack E w
     let q16 := Real.log q15
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q18 := World.loss w 2
     let q19 := Real.log q18
     let q20 := Model.rho E.toModel w (X - P - α H)
     let q21 : ℝ := Tropic.Op.sup Mist.kit q7 q20
     let q22 := Real.log q21
     let q23 : ℝ := Tropic.Op.sub Mist.kit q22 q8
     let q24 : ℝ := Tropic.Op.mul Mist.kit q18 q21
     let q25 := Real.log q24
     let q26 : ℝ := Tropic.Op.pow Mist.kit M 3
     let q27 := Real.log q2
     let q28 : ℝ := Tropic.Op.add Mist.kit q27 (Real.log q26)
     let q29 : ℝ := Tropic.Op.mul Mist.kit q2 q26
     let q30 := Real.log q29
     let q31 : ℝ := Tropic.Op.sub Mist.kit q28 q30
     let q32 : ℝ := Tropic.Op.sub Mist.kit (Real.log q14) q30
     let q33 : ℝ := Tropic.Op.mul Mist.kit q15 q2
     let q34 := Real.log q33
     let q35 := Real.log q20
     let q36 : ℝ := Tropic.Op.sub Mist.kit q22 q35
     let q37 : (Tropic.Basis Mist.kit) := { base := 647, env := Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log M)
                                              (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => q11)
                                              fun h => Tropic.Op.add Mist.kit q11 (Real.log M)))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11
                                              (Real.log M)) q13) fun h => q13) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) q13) fun h => Real.log q14)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h =>
                                              Tropic.Op.sub Mist.kit q16 (Real.log M)) fun h => q16) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q14)) (Tropic.fork Mist.kit 15 (fun h =>
                                              Tropic.Op.sub Mist.kit q19 q16) fun h => q19))))) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q23) fun h => q22)
       (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.add Mist.kit q19 q22) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q19 q22) q25)) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q25) fun h =>
       Tropic.Op.sub Mist.kit q11 q25) (Tropic.fork Mist.kit 23 (fun h => Real.log q26) (Tropic.fork Mist.kit 24 (fun h => q27) fun h => q28)))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26 (fun h => q31)
       fun h => q30) (Tropic.fork Mist.kit 28 (fun h => q32) fun h => Tropic.Op.add Mist.kit q16 q27)) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q16 q27) q34) fun h => q34)
       (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit q35 q34) (Tropic.fork Mist.kit 33 (fun h => q35) fun h => q36))))) }
     have q38 := Tropic.spot_intro Mist.kit q37 0 (Real.log q4) 647 rfl rfl
     have q39 := Tropic.spot_intro Mist.kit q37 3 (Tropic.Step.zero Mist.kit) 647 rfl rfl
     have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q37 2 q6 647 rfl rfl) _ _ q38 _ _ q39 (Mist.Rule.log_inv q4)
     have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q37 4 q9 647 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q37 5 q8 647 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q37 2 q6 647 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ (Tropic.Lin.rzNeg _ _ _ q41)
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 647 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 647 rfl rfl) 1 32 (@Mist.Rule.log_pow M 32)) _ q42
     have q44 := Tropic.spot_intro Mist.kit q37 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log M)) q13) 647 rfl rfl
     have q45 := Tropic.spot_intro Mist.kit q37 7 (Tropic.Op.add Mist.kit q11 (Real.log M)) 647 rfl rfl
     have q46 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log M)) q13
     have q47 := Tropic.Lin.radd _ _ _ _ q44 _ _ (Tropic.spot_intro Mist.kit q37 9 q13 647 rfl rfl) _ _ q45 q46
     have q48 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q47) 16
     have q49 := Tropic.spot_intro Mist.kit q37 11 (Real.log q14) 647 rfl rfl
     have q50 := Tropic.spot_intro Mist.kit q37 10 (Tropic.Op.sub Mist.kit (Real.log q14) q13) 647 rfl rfl
     have q51 := Tropic.Lin.radd _ _ _ _ q50 _ _ (Tropic.spot_intro Mist.kit q37 9 q13 647 rfl rfl) _ _ q49 (Tropic.Op.subRow Mist.kit (Real.log q14) q13)
     have q52 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzTimes _ _ _ q51 16)
     have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q37 _ (@Tropic.Lin.radd _ q37 q11 _ (@Tropic.spot_intro _ q37 6 q11 647 rfl rfl) _ _ (@Tropic.spot_intro _ q37 1 _ 647 rfl rfl) _ _
       (@Tropic.spot_intro _ q37 7 _ 647 rfl rfl) rfl) 16) _ q52
     have q54 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q37 14 _ 647 rfl rfl) _ _ q49 _ _ (Tropic.spot_intro Mist.kit q37 5 q8 647 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q14))
     have q55 := Tropic.spot_intro Mist.kit q37 13 q16 647 rfl rfl
     have q56 := Tropic.spot_intro Mist.kit q37 16 q19 647 rfl rfl
     have q57 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q37 15 _ 647 rfl rfl) _ _ q55 _ _ q56 (Tropic.Op.subRow Mist.kit q19 q16)
     have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q54 15) _ (Tropic.Lin.rzTimes _ _ _ q57 16)
     have q59 := Tropic.spot_intro Mist.kit q37 12 (Tropic.Op.sub Mist.kit q16 (Real.log M)) 647 rfl rfl
     have q60 := Tropic.spot_intro Mist.kit q37 1 (Real.log M) 647 rfl rfl
     have q61 := Tropic.Lin.radd _ _ _ _ q59 _ _ q60 _ _ q55 (Tropic.Op.subRow Mist.kit q16 (Real.log M))
     have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q61 16) _ q58
     have q63 := Tropic.spot_intro Mist.kit q37 17 q23 647 rfl rfl
     have q64 := Tropic.spot_intro Mist.kit q37 18 q22 647 rfl rfl
     have q65 := Tropic.Lin.radd Mist.kit q37 q23 (Tropic.Pack.spot (Nat.pow 647 17)) q63 q8 (Tropic.Pack.spot (Nat.pow 647 5)) (Tropic.spot_intro Mist.kit q37 5 q8 647 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 647 18)) q64
       (Tropic.Op.subRow Mist.kit q22 q8)
     have q66 := Tropic.Lin.rzTimes Mist.kit q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 17)) (Tropic.Pack.spot (Nat.pow 647 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 18)))) q65 16
     have q67 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q37 q19 _ q56 q22 _ q64 _ _ (@Tropic.spot_intro _ q37 19 _ 647 rfl rfl) rfl) 16
     have q68 := Tropic.spot_intro Mist.kit q37 21 q25 647 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit q37 20 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q19 q22) q25) 647 rfl rfl
     have q70 := Tropic.spot_intro Mist.kit q37 19 (Tropic.Op.add Mist.kit q19 q22) 647 rfl rfl
     have q71 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q19 q22) q25
     have q72 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q69 _ _ q68 _ _ q70 q71)
     have q73 := Tropic.spot_intro Mist.kit q37 22 (Tropic.Op.sub Mist.kit q11 q25) 647 rfl rfl
     have q74 := Tropic.Lin.radd _ _ _ _ q73 _ _ q68 _ _ (Tropic.spot_intro Mist.kit q37 6 q11 647 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q25)
     have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q72 16) _ (Tropic.Lin.rzTimes _ _ _ q74 16)
     have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67) _ q75
     have q77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q43 _ q53) _ (Tropic.Lin.rzPlus _ _ _ q62 _ q76)
     have q78 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q79 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q77) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q39 q78)
     have q80 := Tropic.Step.of_zero Mist.kit (Real.log q14) false Real.log_one
     let q85 := Model.rho E.toModel w P
     have q86 := @Iff.mp (q85 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q85 q14)) (Tropic.Op.leSub Mist.kit q85 q14) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
     have q88 := fun (q84 : ¬Tropic.Good Mist.kit true false q14) => Mist.Rule.bridge_np q85 q14 true q86 q84 (@And.left _ _ (@Model.rho_basic _ w P))
     have q89 := @Iff.mp (1 ≤ q15) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q15)) (Tropic.Op.leSub Mist.kit q14 q15) (And.left (Geo.slack_basic E w))
     have q91 := fun (q83 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.bridge_np q14 q15 true q89 q83 (Classical.byContradiction q88)
     have q92 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 M)) (Tropic.Op.leSub Mist.kit q15 M) (@Budget.slack _ _ _ qi1 _ _ _ _ h)
     have q94 := fun (q82 : ¬Tropic.Good Mist.kit true false M) => Mist.Rule.bridge_np q15 M true q92 q82 (Classical.byContradiction q91)
     have q96 := @Iff.mp (1 ≤ q10 * M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q12)) (Tropic.Op.leSub Mist.kit q14 q12) (@Budget.alpha _ _ _ qi1 _ _ _ _ h)
     have q98 := fun (q81 : Tropic.Good Mist.kit false false q10) => have q95 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ (Tropic.Step.of_zero Mist.kit q10 true q81) (Classical.byContradiction q94) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q95) :)
     let q101 : ℝ := Tropic.Op.sub Mist.kit q5 q7
     have q103 := fun (q100 : Tropic.Good Mist.kit true true q101) => have q102 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q101) (Tropic.Op.leSub Mist.kit q5 q7) q100 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q7 q5) hx q102 :)
     have q104 := Tropic.Step.inv_good Mist.kit q4 q5 (@Eq.refl ℝ q5) true true
     have q108 := fun (q99 : Tropic.Good Mist.kit false false M) => have q105 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q4 31 rfl) q99 :);
       have q106 := (Iff.mpr q104 (Tropic.Step.of_zero Mist.kit q4 true q105) :); (Mist.Rule.bridge_pn q5 q7 false q103 (@And.left _ _ (@Model.rho_basic _ w _)) q106 :)
     have q109 := Tropic.Step.prod_nz Mist.kit q10 M q12 rfl q98 q108
     have q110 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log M)) q13) false (Mist.Rule.log_mul _ _ _ rfl q109)
     have q111 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 647 8)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q44 q110) 16
     have q112 := Mist.Rule.bridge_lr q14 q12 false q96 (Tropic.Step.pos_one Mist.kit)
     have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 10))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q50 q112) 16
     have q114 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 647 11)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q49 q80) _ (Tropic.Lin.plus _ _ _ _ _ q111 _ q113)
     have q116 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q24)) (Tropic.Op.leSub Mist.kit q10 q24) (@And.right _ _ (@And.right _ _ (@Model.rho_sub_rules _ w _ _)))
     have q117 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q15)) (Tropic.Op.leSub Mist.kit q18 q15) (And.right (Geo.slack_basic E w))
     have q118 := Mist.Rule.bridge_nn q21 q20 false (Tropic.Op.maxY Mist.kit q7 q20) (@And.left _ _ (@Model.rho_basic _ w _))
     have q122 := fun (q115 : Tropic.Good Mist.kit true true q15) => have q119 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 rfl true false (Mist.Rule.bridge_nn q18 q15 true q117 q115) q118 :);
       have q120 := (Tropic.Step.prod_sign Mist.kit q10 M q12 (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q119) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q120) :)
     have q123 := Tropic.Lin.ofGood _ _ true q9 true _ _ q59 (Mist.Rule.bridge_lr q15 M false q92 q122)
     have q124 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 12))) q123 16
     have q125 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q14)) (Tropic.Op.leSub Mist.kit q7 q14) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q131 := fun (q127 : ¬Tropic.Good Mist.kit true false q18) => have q128 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 rfl true false (Tropic.Step.sign_cover _ _ q127) q118 :); have q129 := (Tropic.Step.prod_sign Mist.kit q10 M q12
       (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q128) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q129) :)
     have q133 := Tropic.spot_intro Mist.kit q37 28 q32 647 rfl rfl
     have q134 := Tropic.spot_intro Mist.kit q37 23 (Real.log q26) 647 rfl rfl
     have q135 := Tropic.Lin.rscale _ _ _ _ q134 _ _ q60 _ _ (Mist.Rule.log_pow M 3)
     have q136 := Tropic.Lin.rzPlus _ _ _ q135 _ (@Tropic.Lin.rzNeg _ q37 _ (@Tropic.Lin.radd _ q37 q27 _ (@Tropic.spot_intro _ q37 24 q27 647 rfl rfl) _ _ q134 q28 _ (@Tropic.spot_intro _ q37 25 q28 647 rfl rfl) rfl))
     have q137 := Tropic.spot_intro Mist.kit q37 26 q31 647 rfl rfl
     have q138 := Tropic.spot_intro Mist.kit q37 27 q30 647 rfl rfl
     have q139 := Tropic.spot_intro Mist.kit q37 25 q28 647 rfl rfl
     have q140 := Tropic.Lin.radd Mist.kit q37 q31 (Tropic.Pack.spot (Nat.pow 647 26)) q137 q30 (Tropic.Pack.spot (Nat.pow 647 27)) q138 q28 (Tropic.Pack.spot (Nat.pow 647 25)) q139 (Tropic.Op.subRow Mist.kit q28 q30)
     have q141 := Tropic.Lin.radd _ _ _ _ q133 _ _ q138 _ _ q49 (Tropic.Op.subRow Mist.kit (Real.log q14) q30)
     have q142 := Tropic.Lin.rzPlus _ _ _ q140 _ (Tropic.Lin.rzNeg _ _ _ q141)
     have q143 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q136 _ q142) _ (@Tropic.Lin.rzPlus _ q37 _ (@Tropic.Lin.rzPlus _ q37 _ (@Tropic.Lin.radd _ q37 q11 _
       (Tropic.spot_intro Mist.kit q37 6 q11 647 rfl rfl) _ _ q60 _ _ q45 rfl) _ (Tropic.Lin.rzNeg _ _ _ q47)) _ (@Tropic.Lin.rzPlus _ q37 _ q51 _ (@Tropic.Lin.rzTimes _ q37 _ q61 2)))
     have q144 := Tropic.spot_intro Mist.kit q37 24 q27 647 rfl rfl
     have q145 := Tropic.Lin.radd _ _ _ _ q55 _ _ q144 _ _ (@Tropic.spot_intro _ q37 29 _ 647 rfl rfl) rfl
     have q146 := Tropic.spot_intro Mist.kit q37 31 q34 647 rfl rfl
     have q147 := Tropic.spot_intro Mist.kit q37 30 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q16 q27) q34) 647 rfl rfl
     have q148 := Tropic.spot_intro Mist.kit q37 29 (Tropic.Op.add Mist.kit q16 q27) 647 rfl rfl
     have q149 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q16 q27) q34
     have q150 := Tropic.Lin.radd _ _ _ _ q147 _ _ q146 _ _ q148 q149
     have q151 := Tropic.Lin.rzPlus _ _ _ q145 _ (Tropic.Lin.rzNeg _ _ _ q150)
     have q152 := Tropic.spot_intro Mist.kit q37 33 q35 647 rfl rfl
     have q153 := Tropic.spot_intro Mist.kit q37 32 (Tropic.Op.sub Mist.kit q35 q34) 647 rfl rfl
     have q154 := Tropic.Lin.radd _ _ _ _ q153 _ _ q146 _ _ q152 (Tropic.Op.subRow Mist.kit q35 q34)
     have q155 := Tropic.Lin.rzPlus _ _ _ q151 _ (Tropic.Lin.rzPlus _ _ _ q154 _ q57)
     have q156 := Tropic.spot_intro Mist.kit q37 34 q36 647 rfl rfl
     have q157 := Tropic.Lin.radd Mist.kit q37 q36 (Tropic.Pack.spot (Nat.pow 647 34)) q156 q35 (Tropic.Pack.spot (Nat.pow 647 33)) q152 q22 (Tropic.Pack.spot (Nat.pow 647 18)) q64 (Tropic.Op.subRow Mist.kit q22 q35)
     have q158 := Tropic.Lin.rzPlus _ _ _ q157 _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q64 _ _ q70 rfl)
     have q159 := Tropic.Lin.rzPlus _ _ _ q158 _ (Tropic.Lin.rzPlus _ _ _ q72 _ q74)
     have q160 := Tropic.Lin.rzPlus _ _ _ q143 _ (Tropic.Lin.rzPlus _ _ _ q155 _ q159)
     have q163 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q33)) (Tropic.Op.leSub Mist.kit q20 q33) (@And.right _ _ (@Geo.delta_compare E w _))
     have q175 := fun (q170 : Tropic.Good Mist.kit false false q26) => have q171 := (@Iff.mp (Tropic.Good Mist.kit false false q26) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q26 2 rfl) q170 :);
       have q172 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q4 31 rfl) q171 :); have q173 := (Iff.mpr q104 (Tropic.Step.of_zero Mist.kit q4 true q172) :);
       (Mist.Rule.bridge_pn q5 q7 false q103 (@And.left _ _ (@Model.rho_basic _ w _)) q173 :)
     have q179 := Tropic.Lin.ofGood _ _ true q32 true _ _ q59 (Mist.Rule.bridge_lr q15 M false q92 q122)
     have q180 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 12))) q179 2
     have q181 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 10))) (Tropic.Lin.ofGood _ _ true q32 true _ _ q50 q112) _ q180
     have q182 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 647 8)) (@Tropic.Lin.ofGood _ q37 _ q32 _ _ _ q44 q110) _ q181
     have q188 := fun (q183 : Tropic.Good Mist.kit false false q15) => have q184 := (Mist.Rule.bridge_nn q18 q15 true q117 (Tropic.Step.of_zero Mist.kit q15 true q183) :);
       have q185 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 rfl true false q184 q118 :); have q186 := (Tropic.Step.prod_sign Mist.kit q10 M q12 (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q185)
       (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q186) :)
     have q201 := fun (q197 : Tropic.Good Mist.kit true true q18) => have q198 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 (@Eq.refl ℝ q24) true false q197 q118 :); have q199 := (Tropic.Step.prod_sign Mist.kit q10 M q12
       (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q198) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q199) :)
     have q202 := Tropic.Lin.ofGood _ _ true q32 true _ _ (@Tropic.spot_intro _ q37 15 _ 647 rfl rfl) (Mist.Rule.bridge_lr q18 q15 false q117 q201)
     have q211 := fun (q207 : Tropic.Good Mist.kit false false q18) => have q208 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 (@Eq.refl ℝ q24) true false (Tropic.Step.of_zero Mist.kit q18 true q207) q118 :);
       have q209 := (Tropic.Step.prod_sign Mist.kit q10 M q12 (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q208) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q209) :)
     have q216 := fun (q212 : Tropic.Good Mist.kit false false q21) => have q213 := (Tropic.Step.prod_sign _ _ _ q24 rfl _ _ (Classical.byContradiction q131) (Tropic.Step.of_zero Mist.kit q21 true q212) :);
       have q214 := (Tropic.Step.prod_sign Mist.kit q10 M q12 (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q213) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q214) :)
     have q217 := Tropic.Step.prod_nz Mist.kit q18 q21 q24 rfl q211 q216
     have q218 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q19 q22) q25) false (Mist.Rule.log_mul _ _ _ rfl q217)
     have q222 := fun (q219 : Tropic.Good Mist.kit true true q10) => have q220 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q219 (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q220) :)
     have q223 := Tropic.Lin.ofGood _ _ true q32 true _ _ q73 (Mist.Rule.bridge_lr q10 q24 false q116 q222)
     have q224 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 647 20)) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q69 q218) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 22))) q223
     let q228 : ℝ := Tropic.Op.sub Mist.kit q14 q29
     have q251 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q37 15 _ 647 rfl rfl) (Mist.Rule.bridge_lr q18 q15 false q117 q201)
     have q252 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 15))) q251 16
     have q257 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 647 20)) (@Tropic.Lin.ofGood _ q37 _ q9 _ _ _ q69 q218) 16
     have q258 := Tropic.Lin.ofGood _ _ true q9 true _ _ q73 (Mist.Rule.bridge_lr q10 q24 false q116 q222)
     have q259 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 22))) q258 16
     have q263 := fun (q1 : ¬1 ≤ q3) => have q230 := (fun (q227 : Tropic.Good Mist.kit true true q228) => have q229 := (@Iff.mpr (1 ≤ q3) (Tropic.Good Mist.kit true true q228) (Tropic.Op.leSub Mist.kit q14 q29) q227 :); (q1 q229 :) :);
       have q243 := (fun (q132 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q21 q7)) => have q164 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q20 q132) :); have q169 := (fun
       (q161 : Tropic.Good Mist.kit false false q2) => have q162 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ (Classical.byContradiction q91) (Tropic.Step.of_zero Mist.kit q2 true q161) :); have q165 := (Mist.Rule.bridge_nn q21 q20 true q164
       (Mist.Rule.bridge_nn q20 q33 true q163 q162) :); have q166 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 (@Eq.refl ℝ q24) false true (Classical.byContradiction q131) q165 :); have q167 := (Tropic.Step.prod_sign Mist.kit q10 M q12
       (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q166) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q167) :) :);
       have q176 := (Tropic.Step.prod_nz Mist.kit q2 q26 q29 (@Eq.refl ℝ q29) q169 q175 :); have q177 := (Tropic.Step.of_zero Mist.kit q31 true (Mist.Rule.log_mul _ _ _ rfl q176) :); have q178 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q32 _ q160) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 26))) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q137 q177) :); have q189 := (Tropic.Step.prod_nz Mist.kit q15 q2 q33 rfl q188 q169 :);
       have q190 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q16 q27) q34) false (Mist.Rule.log_mul _ _ _ rfl q189) :); have q195 := (fun (q191 : Tropic.Good Mist.kit true true q20) =>
       have q192 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 (@Eq.refl ℝ q24) false true (Classical.byContradiction q131) (Mist.Rule.bridge_nn q21 q20 true q164 q191) :); have q193 := (Tropic.Step.prod_sign Mist.kit q10 M q12
       (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q192) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q193) :) :);
       have q196 := (Tropic.Lin.ofGood _ _ true q32 true _ _ q153 (Mist.Rule.bridge_lr q20 q33 false q163 q195) :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 32))) q196 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 647 15))) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 647 30)) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q147 q190) _ q203 :); have q205 := (Mist.Rule.bridge_eq _ _
       (Tropic.Op.maxComp Mist.kit q7 q20 q132) :); have q206 := (Tropic.Lin.ofGood Mist.kit q37 true q32 true q36 (Tropic.Pack.spot (Nat.pow 647 34)) q156 (Tropic.Step.of_zero Mist.kit q36 true q205) :);
       have q225 := (Tropic.Lin.plus Mist.kit q37 true q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 34))) q206 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 22)))) q224 :);
       have q226 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q178 _ q182) _ (Tropic.Lin.plus _ _ _ _ _ q204 _ q225) :); have q238 := (fun (q232 : ¬Tropic.Good Mist.kit true false q2) =>
       have q233 := (Tropic.Step.prod_sign _ _ q2 q33 rfl _ true (Classical.byContradiction q91) (Tropic.Step.sign_cover _ _ q232) :); have q234 := (Mist.Rule.bridge_nn q21 q20 true q164 (Mist.Rule.bridge_nn q20 q33 true q163 q233) :);
       have q235 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 (@Eq.refl ℝ q24) false true (Classical.byContradiction q131) q234 :); have q236 := (Tropic.Step.prod_sign Mist.kit q10 M q12 (@Eq.refl ℝ q12) true false
       (Mist.Rule.bridge_nn q10 q24 true q116 q235) (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q236) :) :); have q239 := (Tropic.Step.prod_sign _ _ _ q29 rfl _ _
       (Classical.byContradiction q238) (@Iff.mpr _ _ (@Tropic.Step.pow_odd _ M q26 1 rfl _) (Classical.byContradiction q94)) :); have q241 := (fun (q231 : Tropic.Good Mist.kit true true q29) => Tropic.Step.prod_nz Mist.kit q2 q26 q29
       (@Eq.refl ℝ q29) q169 q175 (Tropic.Step.sign_zero _ _ q239 q231) :); (Tropic.Lin.finish Mist.kit q37 true q32 true (Tropic.Pack.spot (Nat.pow 647 28)) q133 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 647 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 647 1)) 3))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 24)) (Tropic.Pack.spot (Nat.pow 647 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 25)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 647 26)) (Tropic.Pack.spot (Nat.pow 647 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 28))
       (Tropic.Pack.spot (Nat.pow 647 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 6)) (Tropic.Pack.spot
       (Nat.pow 647 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 8)) (Tropic.Pack.spot (Nat.pow 647 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 647 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 10)) (Tropic.Pack.spot (Nat.pow 647 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 11)))) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 12)) (Tropic.Pack.spot (Nat.pow 647 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 13)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 13)) (Tropic.Pack.spot (Nat.pow 647 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 29)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 647 30)) (Tropic.Pack.spot (Nat.pow 647 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 32))
       (Tropic.Pack.spot (Nat.pow 647 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 15)) (Tropic.Pack.spot (Nat.pow 647 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 647 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 34)) (Tropic.Pack.spot (Nat.pow 647 33))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 647 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 16)) (Tropic.Pack.spot (Nat.pow 647 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 19))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 20)) (Tropic.Pack.spot (Nat.pow 647 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 647 22)) (Tropic.Pack.spot (Nat.pow 647 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 6)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 8))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 10))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 12))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 30))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 34))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 647 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 22))))))) q226 0 (@Tropic.checked _ q37 _ 647 rfl rfl) (Mist.Rule.bridge_s q14 q29 false q230 q241) :) :);
       have q244 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q243) :); have q248 := (fun (q126 : Tropic.Good Mist.kit true true q7) => have q245 := (Tropic.Step.prod_sign Mist.kit q18 q21 q24 (@Eq.refl ℝ q24) false true
       (Classical.byContradiction q131) (Mist.Rule.bridge_nn q21 q7 true q244 q126) :); have q246 := (Tropic.Step.prod_sign Mist.kit q10 M q12 (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q10 q24 true q116 q245)
       (Classical.byContradiction q94) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q14 q12 true q96 q246) :) :); have q249 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q37 14 _ 647 rfl rfl)
       (Mist.Rule.bridge_lr q7 q14 false q125 q248) :); have q250 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 14))) q249 15 :); have q253 := (Tropic.Lin.plus _ _ _ _ _ q124 _
       (Tropic.Lin.plus _ _ _ _ _ q250 _ q252) :); have q254 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q243) :); have q255 := (Tropic.Lin.ofGood Mist.kit q37 true q9 true q23 (Tropic.Pack.spot (Nat.pow 647 17)) q63
       (Tropic.Step.of_zero Mist.kit q23 true q254) :); have q256 := (Tropic.Lin.times Mist.kit q37 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 17))) q255 16 :); have q260 := (Tropic.Lin.plus _ _ _ _ _ q256 _
       (Tropic.Lin.plus _ _ _ _ _ q257 _ q259) :); have q261 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q79 _ q114) _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q260) :);
       (Tropic.Lin.finish Mist.kit q37 true q9 true (Tropic.Pack.spot (Nat.pow 647 4)) (@Tropic.spot_intro _ _ 4 _ 647 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 647 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 647 1)) 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 647 2)) (Tropic.Pack.spot (Nat.pow 647 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 4))
          (Tropic.Pack.spot (Nat.pow 647 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 2))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 6)) (Tropic.Pack.spot
          (Nat.pow 647 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 7)))) 16) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 8)) (Tropic.Pack.spot
          (Nat.pow 647 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 7))))) 16) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 10)) (Tropic.Pack.spot (Nat.pow 647 9))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 647 11)))) 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 12)) (Tropic.Pack.spot (Nat.pow 647 1))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 647 13)))) 16) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 14)) (Tropic.Pack.spot (Nat.pow 647 11))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 647 5)))) 15) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 15)) (Tropic.Pack.spot (Nat.pow 647 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 16)))) 16))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 17)) (Tropic.Pack.spot (Nat.pow 647 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 18)))) 16) (Tropic.Pack.times
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 16)) (Tropic.Pack.spot (Nat.pow 647 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 19)))) 16)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 647 20)) (Tropic.Pack.spot (Nat.pow 647 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 19))))) 16) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 647 22)) (Tropic.Pack.spot (Nat.pow 647 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 6)))) 16))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 647 11)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 647 8)) 16) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 10))) 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 12))) 16) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 14))) 15) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 647 15))) 16))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 17))) 16) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 647 20)) 16) (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 647 22))) 16))))) q261 0 (@Tropic.checked _ q37 _ 647 rfl rfl) (Mist.Rule.bridge_s q5 q7 false q103 q248) :)
     exact Classical.byContradiction q263)
  apply h.disk.maximum _ h.disk.mem
  · filter_upwards [h.disk.near, h.disk.avoid P, L.formula.filter_mono h.disk.generic]
      with X hx hne hf
    obtain ⟨hu,_,hu'⟩ := param_local (P := P) (h.tiny.lt hx)
    rw [eval_inv, eval_mul hf.1.reg hu, map_inv₀, map_mul, hf.2]
    simp only [mul_inv, ← inv_pow, inv_div]
    have hb : (E.delta w (d • X) / E.delta w (H.b + d • X)) ^ j ≤ (M ^ j) ^ 4 := by
      apply raise (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 _
                       let q2 := E.delta w (d • X)
                       let q3 := E.delta w (H.b + d • X)
                       let q5 := Geo.slack E w
                       have q6 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q5
                       have q7 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q5)) q6 (And.left (Geo.slack_basic E w))
                       have q9 := fun (q4 : Tropic.Good Mist.kit false false q5) => have q8 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q5 true q7 (Tropic.Step.of_zero Mist.kit q5 true q4) :); (Tropic.Step.pos_one _ q8 :)
                       have q11 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl false false
                       let q15 := Tropic.Op.mul Mist.kit q5 q3
                       have q17 := fun (q14 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.bridge_np (Model.rho E.toModel w (H.b + d • X)) q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q15) (@And.right _ _
                         (@Geo.delta_compare E w _))) q14 (@And.left _ _ (@Model.rho_basic _ w _))
                       let q20 := Model.rho E.toModel w H.b
                       have q21 := Tropic.Op.leSub Mist.kit q20 (Tropic.Step.one Mist.kit)
                       have q22 := @Iff.mp (q20 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 (Tropic.Step.one Mist.kit))) q21 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                       have q24 := fun (q19 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q20 (Tropic.Step.one Mist.kit) true q22 q19 (@And.left _ _ (@Model.rho_basic _ w _))
                       have q26 := fun (q18 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q5 true q7 q18 (Classical.byContradiction q24)
                       let q33 := Tropic.Op.mul Mist.kit q5 q2
                       have q35 := fun (q32 : ¬Tropic.Good Mist.kit true false q33) => Mist.Rule.bridge_np (Model.rho E.toModel w (d • X)) q33 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q33) (@And.right _ _ (@Geo.delta_compare E w _))) q32
                         (@And.left _ _ (@Model.rho_basic _ w _))
                       have q40 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true false
                       have q46 := fun (q1 : ¬0 ≤ q2 / q3) => have q13 := (fun (q10 : Tropic.Good Mist.kit false false q3) => have q12 := (Tropic.Step.prod_right _ q2 _ (Tropic.Op.div Mist.kit q2 q3) (Tropic.Op.divRow Mist.kit q2 q3)
                         (Iff.mpr q11 q10) :); (q1 (Tropic.Step.of_zero _ _ false q12) :) :); have q31 := (fun (q29 : Tropic.Good Mist.kit false false q2) => have q30 := (Tropic.Step.prod_left Mist.kit q2 (Tropic.Op.inv Mist.kit q3)
                         (Tropic.Op.div Mist.kit q2 q3) (Tropic.Op.divRow Mist.kit q2 q3) q29 :); (q1 (Tropic.Step.of_zero _ _ false q30) :) :); have q39 := (fun (q28 : ¬Tropic.Good Mist.kit true false q2) =>
                         have q36 := (Tropic.Step.prod_sign _ _ q2 q33 rfl _ true (Classical.byContradiction q26) (Tropic.Step.sign_cover _ _ q28) :); have q37 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q35) q36 :);
                         (Tropic.Step.prod_nz Mist.kit q5 q2 q33 (@Eq.refl ℝ q33) q9 q31 q37 :) :); have q42 := (fun (q27 : Tropic.Good Mist.kit true false q3) => have q41 := (Tropic.Step.prod_sign _ _ _ (Tropic.Op.div Mist.kit q2 q3)
                         (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Classical.byContradiction q39) (Iff.mpr q40 q27) :); (q1 q41 :) :); have q43 := (Tropic.Step.prod_sign _ _ q3 q15 rfl _ true (Classical.byContradiction q26)
                         (Tropic.Step.sign_cover _ _ q42) :); have q44 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q17) q43 :); (Tropic.Step.prod_nz Mist.kit q5 q3 q15 (@Eq.refl ℝ q15) q9 q13 q44 :)
                       exact Classical.byContradiction q46))
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 := E.delta w (d • X)
       let q3 := H.b + d • X
       let q4 := E.delta w q3
       let q5 : ℝ := Tropic.Op.inv Mist.kit q4
       let q6 := Real.log q5
       let q7 := Real.log q4
       let q8 := Real.log q2
       let q9 : ℝ := Tropic.Op.add Mist.kit q8 q6
       let q10 : ℝ := Tropic.Op.div Mist.kit q2 q4
       let q11 := Real.log q10
       let q12 : ℝ := Tropic.Op.sub Mist.kit q9 q11
       let q13 : ℝ := Tropic.Op.pow Mist.kit M 4
       let q14 : ℝ := Tropic.Op.sub Mist.kit q11 (Real.log q13)
       let q15 : ℝ := Tropic.Op.pow Mist.kit M 2
       let q16 := Model.rho E.toModel w q3
       let q17 := Real.log q16
       let q18 : ℝ := Tropic.Op.add Mist.kit q17 (Real.log q15)
       let q19 : ℝ := Tropic.Op.mul Mist.kit q16 q15
       let q20 := Real.log q19
       let q21 : ℝ := Tropic.Op.sub Mist.kit q18 q20
       let q22 : ℝ := Tropic.Step.one Mist.kit
       let q23 := Geo.slack E w
       let q24 := Real.log q23
       let q25 := Model.rho E.toModel w (d • X)
       let q26 := Real.log q25
       let q27 : ℝ := Tropic.Op.add Mist.kit q24 q26
       let q28 : ℝ := Tropic.Op.mul Mist.kit q23 q25
       let q29 := Real.log q28
       let q30 : ℝ := Tropic.Op.sub Mist.kit q27 q29
       let q31 : ℝ := Tropic.Op.add Mist.kit q24 q7
       let q32 : ℝ := Tropic.Op.mul Mist.kit q23 q4
       let q33 := Real.log q32
       let q34 : ℝ := Tropic.Op.sub Mist.kit q31 q33
       let q35 : (Tropic.Basis Mist.kit) := { base := 69, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => q7) fun h =>
                                                Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q8) fun h => q9) (Tropic.fork Mist.kit 5 (fun h => q12) fun h => q11))) (Tropic.fork Mist.kit 9
                                                (Tropic.fork Mist.kit 7 (fun h => Real.log q13) (Tropic.fork Mist.kit 8 (fun h => Real.log M) fun h => q14)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q15) fun h =>
                                                q17) (Tropic.fork Mist.kit 12 (fun h => q18) fun h => q21)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => q20) (Tropic.fork Mist.kit 15 (fun h =>
         Tropic.Op.sub Mist.kit (Real.log q22) q20) fun h => Real.log q22)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit q24 (Real.log M)) fun h => q24) (Tropic.fork Mist.kit 19 (fun h => q26) fun h =>
         q27))) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q30) fun h => q29) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit q8 q29) fun h => q31)) (Tropic.fork Mist.kit 26
         (Tropic.fork Mist.kit 25 (fun h => q34) fun h => q33) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit q17 q33) fun h => Tropic.Op.sub Mist.kit q26 (Real.log q22))))) }
       have q36 := Tropic.spot_intro Mist.kit q35 2 (Tropic.Step.zero Mist.kit) 69 rfl rfl
       have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 0 q6 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 1 q7 69 rfl rfl) _ _ q36 (Mist.Rule.log_inv q4)
       have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 3 q8 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 0 q6 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 4 q9 69 rfl rfl) rfl
       have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) _ q38
       have q40 := Tropic.spot_intro Mist.kit q35 7 (Real.log q13) 69 rfl rfl
       have q41 := Tropic.spot_intro Mist.kit q35 8 (Real.log M) 69 rfl rfl
       have q42 := Tropic.Lin.rscale Mist.kit q35 (Real.log q13) (Tropic.Pack.spot (Nat.pow 69 7)) q40 (Real.log M) (Tropic.Pack.spot (Nat.pow 69 8)) q41 1 4 (Mist.Rule.log_pow M 4)
       have q43 := Tropic.Lin.radd Mist.kit q35 q12 (Tropic.Pack.spot (Nat.pow 69 5)) (Tropic.spot_intro Mist.kit q35 5 q12 69 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 69 6)) (Tropic.spot_intro Mist.kit q35 6 q11 69 rfl rfl) q9
         (Tropic.Pack.spot (Nat.pow 69 4)) (Tropic.spot_intro Mist.kit q35 4 q9 69 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q11)
       have q44 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 5)) (Tropic.Pack.spot (Nat.pow 69 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4)))) q43
       have q45 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q42)
       have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 9 q14 69 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro Mist.kit q35 6 q11 69 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q13))
       have q47 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6)))) q46
       have q48 := Tropic.spot_intro Mist.kit q35 10 (Real.log q15) 69 rfl rfl
       have q49 := Tropic.Lin.rscale _ _ _ _ q48 _ _ q41 _ _ (Mist.Rule.log_pow M 2)
       have q50 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzNeg _ _ _ q49)
       have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 11 q17 69 rfl rfl) _ _ q48 _ _ (Tropic.spot_intro Mist.kit q35 12 q18 69 rfl rfl) (@Eq.refl ℝ q18)
       have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 13 q21 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 14 q20 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 12 q18 69 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
       have q53 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzNeg _ _ _ q52)
       have q54 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q53)
       have q55 := Tropic.spot_intro Mist.kit q35 16 (Real.log q22) 69 rfl rfl
       have q56 := Tropic.spot_intro Mist.kit q35 15 (Tropic.Op.sub Mist.kit (Real.log q22) q20) 69 rfl rfl
       have q57 := Tropic.Lin.radd _ _ _ _ q56 _ _ (Tropic.spot_intro Mist.kit q35 14 q20 69 rfl rfl) _ _ q55 (Tropic.Op.subRow Mist.kit (Real.log q22) q20)
       have q58 := Tropic.spot_intro Mist.kit q35 17 (Tropic.Op.sub Mist.kit q24 (Real.log M)) 69 rfl rfl
       have q59 := Tropic.Lin.radd _ _ _ _ q58 _ _ q41 _ _ (Tropic.spot_intro Mist.kit q35 18 q24 69 rfl rfl) (Tropic.Op.subRow Mist.kit q24 (Real.log M))
       have q60 := Tropic.Lin.rzTimes Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18)))) q59 2
       have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 18 q24 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 19 q26 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 20 q27 69 rfl rfl) (@Eq.refl ℝ q27)
       have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 21 q30 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 22 q29 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 20 q27 69 rfl rfl) (Tropic.Op.subRow Mist.kit q27 q29)
       have q63 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzNeg _ _ _ q62)
       have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q60) _ q63
       have q65 := Tropic.Lin.radd Mist.kit q35 q34 (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.spot_intro Mist.kit q35 25 q34 69 rfl rfl) q33 (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.spot_intro Mist.kit q35 26 q33 69 rfl rfl) q31
         (Tropic.Pack.spot (Nat.pow 69 24)) (Tropic.spot_intro Mist.kit q35 24 q31 69 rfl rfl) (Tropic.Op.subRow Mist.kit q31 q33)
       have q66 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24)))) q65
       have q67 := Tropic.spot_intro Mist.kit q35 27 (Tropic.Op.sub Mist.kit q17 q33) 69 rfl rfl
       have q68 := Tropic.Lin.radd _ _ _ _ q67 _ _ (Tropic.spot_intro Mist.kit q35 26 q33 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 11 q17 69 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q33)
       have q69 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q35 28 _ 69 rfl rfl) _ _ q55 _ _ (Tropic.spot_intro Mist.kit q35 19 q26 69 rfl rfl) (Tropic.Op.subRow Mist.kit q26 (Real.log q22))
       have q70 := Tropic.Lin.rzPlus _ _ _ q66 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69)
       have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 18 q24 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 1 q7 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 24 q31 69 rfl rfl) rfl
       have q72 := Tropic.spot_intro Mist.kit q35 23 (Tropic.Op.sub Mist.kit q8 q29) 69 rfl rfl
       have q73 := Tropic.Lin.radd _ _ _ _ q72 _ _ (Tropic.spot_intro Mist.kit q35 22 q29 69 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 3 q8 69 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q29)
       have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q73 _ q71) _ q70
       have q75 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q74)
       have q76 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
       have q77 := Tropic.Lin.plus Mist.kit q35 true q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot
         (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4)))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 5)) (Tropic.Pack.spot (Nat.pow 69 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4))))) (Tropic.Pack.plus
         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 8)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 10)) 1)
         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 69 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 13)) (Tropic.Pack.spot (Nat.pow 69 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12))))))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 15)) (Tropic.Pack.spot (Nat.pow 69 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16))))
         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot (Nat.pow 69 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 69 21)) (Tropic.Pack.spot (Nat.pow 69 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23))
         (Tropic.Pack.spot (Nat.pow 69 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 69 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24)))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 27)) (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 69 28)) (Tropic.Pack.spot (Nat.pow 69 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))))))))) (Tropic.Lin.ofZero _ _ true q14 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))
         (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q36 q76)
       let q80 : ℝ := Tropic.Op.sub Mist.kit q10 q13
       let q90 := Model.rho E.toModel w X
       have q91 := @Iff.mp (q90 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q90 q22)) (Tropic.Op.leSub Mist.kit q90 q22) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w X)))
       have q93 := fun (q89 : ¬Tropic.Good Mist.kit true false q22) => Mist.Rule.bridge_np q90 q22 true q91 q89 (@And.left _ _ (@Model.rho_basic _ w X))
       have q94 := @Iff.mp (1 ≤ q23) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q22 q23)) (Tropic.Op.leSub Mist.kit q22 q23) (And.left (Geo.slack_basic E w))
       have q96 := fun (q88 : ¬Tropic.Good Mist.kit true false q23) => Mist.Rule.bridge_np q22 q23 true q94 q88 (Classical.byContradiction q93)
       let q97 : ℝ := Tropic.Op.mul Mist.kit q23 q16
       have q98 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q97)) (Tropic.Op.leSub Mist.kit q4 q97) (And.left (Geo.delta_compare E w q3))
       have q102 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q32)) (Tropic.Op.leSub Mist.kit q16 q32) (@And.right _ _ (Geo.delta_compare E w q3))
       have q104 := @Budget.site _ _ _ qi1 _ _ _ _ (@Budget.of_mem _ _ _ _ qi1 _ _ _ _ h hx)
       have q105 := @Iff.mp (1 ≤ q16 * M ^ 2 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q22 q19)) (Tropic.Op.leSub Mist.kit q22 q19) q104
       have q107 := fun (q87 : Tropic.Good Mist.kit false false q16) => have q99 := (Tropic.Step.prod_right Mist.kit q23 q16 q97 rfl q87 :); have q100 := (Mist.Rule.bridge_nn q4 q97 true q98 (Tropic.Step.of_zero Mist.kit q97 true q99) :);
         have q101 := (Tropic.Step.prod_sign Mist.kit q23 q4 q32 (@Eq.refl ℝ q32) false true (Classical.byContradiction q96) q100 :); have q103 := (Tropic.Step.prod_sign Mist.kit q16 q15 q19 rfl true false
         (Mist.Rule.bridge_nn q16 q32 true q102 q101) (Tropic.Step.pow_even Mist.kit M q15 1 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q22 q19 true q105 q103) :)
       have q111 := fun (q108 : Tropic.Good Mist.kit false false q15) => have q109 := (Tropic.Step.prod_sign Mist.kit q16 q15 q19 (@Eq.refl ℝ q19) false true (And.left (Model.rho_basic E.toModel w q3))
         (Tropic.Step.of_zero Mist.kit q15 true q108) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q22 q19 true q105 q109) :)
       have q112 := Tropic.Step.prod_nz Mist.kit q16 q15 q19 rfl q107 q111
       have q113 := Tropic.Step.of_zero Mist.kit q21 false (Mist.Rule.log_mul _ _ _ rfl q112)
       have q114 := Tropic.Lin.ofGood Mist.kit q35 true q14 false q21 (Tropic.Pack.spot (Nat.pow 69 13)) (Tropic.spot_intro Mist.kit q35 13 q21 69 rfl rfl) q113
       have q115 := Mist.Rule.bridge_lr q22 q19 false q105 (Tropic.Step.pos_one Mist.kit)
       have q116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 13)) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 15))) (Tropic.Lin.ofGood _ _ true q14 true _ _ q56 q115)
       have q119 := Tropic.Step.inv_good Mist.kit q4 q5 rfl true false
       have q121 := Tropic.Step.inv_good Mist.kit q4 q5 rfl true true
       have q125 := fun (q120 : ¬Tropic.Good Mist.kit true false q5) => have q122 := (Tropic.Step.prod_sign _ _ _ q32 (@Eq.refl ℝ q32) _ _ (Classical.byContradiction q96) (Iff.mp q121 (Tropic.Step.sign_cover _ _ q120)) :);
         have q123 := (Tropic.Step.prod_sign Mist.kit q16 q15 q19 rfl true false (Mist.Rule.bridge_nn q16 q32 true q102 q122) (Tropic.Step.pow_even Mist.kit M q15 1 rfl) :);
         (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q22 q19 true q105 q123) :)
       have q129 := fun (q118 : Tropic.Good Mist.kit true true q23) => have q126 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ _ q118 (Iff.mp q119 (Classical.byContradiction q125)) :);
         have q127 := (Tropic.Step.prod_sign Mist.kit q16 q15 q19 rfl true false (Mist.Rule.bridge_nn q16 q32 true q102 q126) (Tropic.Step.pow_even Mist.kit M q15 1 rfl) :);
         (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q22 q19 true q105 q127) :)
       have q130 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 M)) (Tropic.Op.leSub Mist.kit q23 M) (@Budget.slack _ _ _ qi1 _ _ _ _ h)
       have q131 := Tropic.Lin.ofGood Mist.kit q35 true q14 true (Tropic.Op.sub Mist.kit q24 (Real.log M)) (Tropic.Pack.spot (Nat.pow 69 17)) q58 (Mist.Rule.bridge_lr q23 M false q130 q129)
       have q132 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q131 2
       have q137 := fun (q133 : Tropic.Good Mist.kit false false q23) => have q134 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ _ (Tropic.Step.of_zero Mist.kit q23 true q133) (Iff.mp q119 (Classical.byContradiction q125)) :);
         have q135 := (Tropic.Step.prod_sign Mist.kit q16 q15 q19 rfl true false (Mist.Rule.bridge_nn q16 q32 true q102 q134) (Tropic.Step.pow_even Mist.kit M q15 1 rfl) :);
         (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q22 q19 true q105 q135) :)
       let q144 : ℝ := Tropic.Op.mul Mist.kit q23 q2
       have q145 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q144)) (Tropic.Op.leSub Mist.kit q25 q144) (@And.right _ _ (@Geo.delta_compare E w _))
       have q147 := fun (q143 : ¬Tropic.Good Mist.kit true false q144) => Mist.Rule.bridge_np q25 q144 true q145 q143 (And.left (Model.rho_basic E.toModel w (d • X)))
       have q149 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q28)) (Tropic.Op.leSub Mist.kit q2 q28) (@And.left _ _ (@Geo.delta_compare E w _))
       have q165 := Tropic.Step.inv_good Mist.kit q4 q5 rfl false false
       have q175 := fun (q172 : Tropic.Good Mist.kit true true q16) => have q173 := (Tropic.Step.prod_sign Mist.kit q16 q15 q19 (@Eq.refl ℝ q19) true false q172 (Tropic.Step.pow_even Mist.kit M q15 1 rfl) :);
         (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q22 q19 true q105 q173) :)
       have q176 := Tropic.Lin.ofGood _ _ true q14 true _ _ q67 (Mist.Rule.bridge_lr q16 q32 false q102 q175)
       have q183 := @Iff.mp (q25 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q22)) (Tropic.Op.leSub Mist.kit q25 q22) (@And.left _ _ (@And.right _ _ (Model.rho_basic E.toModel w (d • X))))
       have q184 := Tropic.spot_intro Mist.kit q35 28 (Tropic.Op.sub Mist.kit q26 (Real.log q22)) 69 rfl rfl
       have q196 := fun (q190 : Tropic.Good Mist.kit true true q13) => have q191 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit M q13 2 rfl) q190 :); have q192 := (@Iff.mp (Tropic.Good Mist.kit false false q13)
         (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q13 3 rfl) q191 :); have q193 := (@Iff.mpr (Tropic.Good Mist.kit false false q15) (Tropic.Good Mist.kit false false M)
         (Tropic.Step.pow_zero_link Mist.kit M q15 1 rfl) q192 :); have q194 := (Tropic.Step.prod_sign Mist.kit q16 q15 q19 (@Eq.refl ℝ q19) false true (And.left (Model.rho_basic E.toModel w q3))
         (Tropic.Step.of_zero Mist.kit q15 true q193) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q22 q19 true q105 q194) :)
       have q198 := fun (q1 : (¬q2 / q4 ≤ M ^ 4 :)) => have q82 := (fun (q79 : Tropic.Good Mist.kit true true q80) => have q81 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q80) (Tropic.Op.leSub Mist.kit q10 q13) q79 :); (q1 q81 :) :);
         have q84 := (fun (q78 : Tropic.Good Mist.kit false false q10) => Mist.Rule.bridge_pn q10 q13 false q82 (Tropic.Step.pow_even Mist.kit M q13 2 rfl) (Tropic.Step.of_zero Mist.kit q10 true q78) :); have q85 := (Mist.Rule.log_mul _ _ _
         (Tropic.Op.divRow Mist.kit q2 q4) q84 :); have q86 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro Mist.kit q35 5 q12 69 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 false q85) :); have q117 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.spot (Nat.pow 69 5)) q86 _ q116 :); have q142 := (fun (q139 : Tropic.Good Mist.kit false false q2) => have q140 := (Tropic.Step.prod_left Mist.kit q2 q5 q10 (Tropic.Op.divRow Mist.kit q2 q4) q139 :);
         (Mist.Rule.bridge_pn q10 q13 false q82 (Tropic.Step.pow_even Mist.kit M q13 2 rfl) (Tropic.Step.of_zero Mist.kit q10 true q140) :) :); have q153 := (fun (q138 : Tropic.Good Mist.kit false false q25) =>
         have q148 := (Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (Classical.byContradiction q96) (Tropic.Step.of_zero Mist.kit q25 true q138) :); have q150 := (Tropic.Step.prod_sign Mist.kit q23 q2 q144 (@Eq.refl ℝ q144) false true
         (Classical.byContradiction q96) (Mist.Rule.bridge_nn q2 q28 true q149 q148) :); have q151 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q147) q150 :); (Tropic.Step.prod_nz Mist.kit q23 q2 q144 rfl q137 q142 q151 :) :);
         have q154 := (Tropic.Step.prod_nz Mist.kit q23 q25 q28 rfl q137 q153 :); have q155 := (Tropic.Step.of_zero Mist.kit q30 false (Mist.Rule.log_mul _ _ _ rfl q154) :); have q156 := (Tropic.Lin.ofGood Mist.kit q35 true q14 false q30
         (Tropic.Pack.spot (Nat.pow 69 21)) (Tropic.spot_intro Mist.kit q35 21 q30 69 rfl rfl) q155 :); have q161 := (fun (q157 : Tropic.Good Mist.kit true true q2) => have q158 := (Tropic.Step.prod_sign _ _ _ q144 rfl _ _
         (Classical.byContradiction q96) q157 :); have q159 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q147) q158 :); (Tropic.Step.prod_nz Mist.kit q23 q2 q144 rfl q137 q142 q159 :) :);
         have q162 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q72 (Mist.Rule.bridge_lr q2 q28 false q149 q161) :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 21)) q156 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 69 23))) q162 :); have q168 := (fun (q164 : Tropic.Good Mist.kit false false q4) => have q166 := (Tropic.Step.prod_right Mist.kit q2 q5 q10 (Tropic.Op.divRow Mist.kit q2 q4) (Iff.mpr q165 q164) :);
         (Mist.Rule.bridge_pn q10 q13 false q82 (Tropic.Step.pow_even Mist.kit M q13 2 rfl) (Tropic.Step.of_zero Mist.kit q10 true q166) :) :); have q169 := (Tropic.Step.prod_nz Mist.kit q23 q4 q32 rfl q137 q168 :);
         have q170 := (Tropic.Step.of_zero Mist.kit q34 false (Mist.Rule.log_mul _ _ _ rfl q169) :); have q171 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro Mist.kit q35 25 q34 69 rfl rfl) q170 :); have q182 := (fun
         (q177 : Tropic.Good Mist.kit true true q25) => have q178 := (Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (Classical.byContradiction q96) q177 :); have q179 := (Tropic.Step.prod_sign Mist.kit q23 q2 q144 (@Eq.refl ℝ q144) false true
         (Classical.byContradiction q96) (Mist.Rule.bridge_nn q2 q28 true q149 q178) :); have q180 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q147) q179 :); (Tropic.Step.prod_nz Mist.kit q23 q2 q144 rfl q137 q142 q180 :) :);
         have q185 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q184 (Mist.Rule.bridge_lr q25 q22 false q183 q182) :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 27))) q176 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 69 28))) q185 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 25)) q171 _ q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q132 _ q163) _ q187 :);
         have q189 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q77 _ q117) _ q188 :);
         (Tropic.Lin.finish Mist.kit q35 true q14 true (Tropic.Pack.spot (Nat.pow 69 9)) (@Tropic.spot_intro _ _ 9 _ 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2))))) (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 3)) (Tropic.Pack.spot (Nat.pow 69 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 69 5)) (Tropic.Pack.spot (Nat.pow 69 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 7)) 1) (Tropic.Pack.swap
            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 8)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 9)) (Tropic.Pack.spot (Nat.pow 69 7)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 8)) 2)))))
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.Pack.spot (Nat.pow 69 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 13)) (Tropic.Pack.spot (Nat.pow 69 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 15)) (Tropic.Pack.spot (Nat.pow 69 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 16)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 69 17)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot
            (Nat.pow 69 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 21)) (Tropic.Pack.spot (Nat.pow 69 22))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 69 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.Pack.spot (Nat.pow 69 22))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 69 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 18)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24))))) (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 69 27)) (Tropic.Pack.spot (Nat.pow 69 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 28)) (Tropic.Pack.spot
            (Nat.pow 69 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 19))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 5)) (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 69 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 69 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 23))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 27))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 69 28))))))) q189 0 (@Tropic.checked _ q35 _ 69 rfl rfl) (Mist.Rule.bridge_s q10 q13 false q82 q196) :)
       exact Classical.byContradiction q198)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := (E.delta w (d • X) / E.delta w (H.b + d • X)) ^ j
     let q3 := E.delta w (X - P)
     let q4 := X - P - α H
     let q5 := E.delta w q4
     let q6 := DFunLike.coe (World.v w) (eval (param E P) X)
     let q7 := M ^ j
     let q8 : ℝ := Tropic.Op.inv Mist.kit L.c
     let q9 := Real.log q2
     let q10 : ℝ := Tropic.Op.add Mist.kit (Real.log q8) q9
     let q11 : ℝ := Tropic.Op.mul Mist.kit q8 q2
     let q12 := Real.log q11
     let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
     let q14 : ℝ := Tropic.Op.inv Mist.kit q5
     let q15 := Real.log q14
     let q16 := Real.log q5
     let q17 := Real.log q3
     let q18 : ℝ := Tropic.Op.add Mist.kit q17 q15
     let q19 : ℝ := Tropic.Op.div Mist.kit q3 q5
     let q20 := Real.log q19
     let q21 : ℝ := Tropic.Op.sub Mist.kit q18 q20
     let q22 : ℝ := Tropic.Op.add Mist.kit q12 q20
     let q23 : ℝ := Tropic.Op.mul Mist.kit q11 q19
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
     let q26 : ℝ := Tropic.Op.inv Mist.kit q6
     let q27 : ℝ := Tropic.Op.add Mist.kit q24 (Real.log q26)
     let q28 : ℝ := Tropic.Op.mul Mist.kit q23 q26
     let q29 := Real.log q28
     let q30 : ℝ := Tropic.Op.sub Mist.kit q27 q29
     let q31 : ℝ := Tropic.Op.pow Mist.kit q7 20
     let q32 := Real.log q31
     let q33 := Real.log q7
     let q34 : ℝ := Tropic.Op.add Mist.kit q32 (Real.log q8)
     let q35 : ℝ := Tropic.Op.div Mist.kit q31 L.c
     let q36 := Real.log q35
     let q37 : ℝ := Tropic.Op.sub Mist.kit q34 q36
     let q38 : ℝ := Tropic.Op.sub Mist.kit q29 q36
     let q39 : ℝ := Tropic.Op.pow Mist.kit q7 4
     let q40 := Real.log q39
     let q41 := Geo.slack E w
     let q42 := Real.log q41
     let q43 : ℝ := Tropic.Op.pow Mist.kit M 3
     let q44 : ℝ := Tropic.Op.add Mist.kit q16 (Real.log q43)
     let q45 : ℝ := Tropic.Op.mul Mist.kit q5 q43
     let q46 := Real.log q45
     let q47 : ℝ := Tropic.Op.sub Mist.kit q44 q46
     let q48 : ℝ := Tropic.Step.one Mist.kit
     let q49 : ℝ := Tropic.Op.pow Mist.kit q41 12
     let q50 : ℝ := Tropic.Op.add Mist.kit (Real.log q6) (Real.log q49)
     let q51 : ℝ := Tropic.Op.mul Mist.kit q6 q49
     let q52 := Real.log q51
     let q53 : ℝ := Tropic.Op.sub Mist.kit q50 q52
     let q54 := Model.rho E.toModel w (X - P)
     let q55 := Real.log q54
     let q56 : ℝ := Tropic.Op.add Mist.kit q42 q55
     let q57 : ℝ := Tropic.Op.mul Mist.kit q41 q54
     let q58 := Real.log q57
     let q59 : ℝ := Tropic.Op.sub Mist.kit q56 q58
     let q60 : (Tropic.Basis Mist.kit) := { base := 245, env := Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q8) (Tropic.fork Mist.kit 1
                                              (fun h => q9) fun h => q10)) (Tropic.fork Mist.kit 3 (fun h => q13) (Tropic.fork Mist.kit 4 (fun h => q12) fun h => q15))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q16)
                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Step.zero Mist.kit) fun h => q17)) (Tropic.fork Mist.kit 9 (fun h => q18) (Tropic.fork Mist.kit 10 (fun h => q21) fun h => q20))))
                                              (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => q22) (Tropic.fork Mist.kit 13 (fun h => q25) fun h => q24)) (Tropic.fork Mist.kit 15 (fun h => Real.log q26)
                                              (Tropic.fork Mist.kit 16 (fun h => Real.log q6) fun h => q27))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => q30) (Tropic.fork Mist.kit 19 (fun h => q29) fun h => q32))
                                              (Tropic.fork Mist.kit 21 (fun h => q33) (Tropic.fork Mist.kit 22 (fun h => q34) fun h => q37))))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 26
       (Tropic.fork Mist.kit 24 (fun h => q36) (Tropic.fork Mist.kit 25 (fun h => q38) fun h => q40)) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit q9 q40) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit q42
       (Real.log M)) fun h => Real.log M))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 30 (fun h => q42) (Tropic.fork Mist.kit 31 (fun h => Real.log q43) fun h => q44)) (Tropic.fork Mist.kit 33 (fun h => q47) (Tropic.fork Mist.kit 34
       (fun h => q46) fun h => Tropic.Op.sub Mist.kit (Real.log q48) q46)))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 36 (fun h => Real.log q48) (Tropic.fork Mist.kit 37 (fun h => Real.log q49) fun h => q50))
       (Tropic.fork Mist.kit 39 (fun h => q53) (Tropic.fork Mist.kit 40 (fun h => q52) fun h => Tropic.Op.sub Mist.kit q55 q52))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => q55) (Tropic.fork Mist.kit 43 (fun h =>
       Tropic.Op.sub Mist.kit (Real.log M) q33) fun h => q56)) (Tropic.fork Mist.kit 45 (fun h => q59) (Tropic.fork Mist.kit 46 (fun h => q58) fun h => Tropic.Op.sub Mist.kit q17 q58))))) }
     have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q60 3 q13 245 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q60 4 q12 245 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q60 2 q10 245 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
     have q62 := Tropic.spot_intro Mist.kit q60 7 (Tropic.Step.zero Mist.kit) 245 rfl rfl
     have q63 := Tropic.Lin.radd Mist.kit q60 q15 (Tropic.Pack.spot (Nat.pow 245 5)) (Tropic.spot_intro Mist.kit q60 5 q15 245 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 245 6)) (Tropic.spot_intro Mist.kit q60 6 q16 245 rfl rfl)
       (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 245 7)) q62 (Mist.Rule.log_inv q5)
     have q64 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 5)) (Tropic.Pack.spot (Nat.pow 245 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7)))) q63
     have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q61) _ q64
     have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 245 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 245 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 245 rfl rfl) rfl) _ q65
     have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q60 8 q17 245 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q60 5 q15 245 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q60 9 q18 245 rfl rfl) rfl
     have q68 := Tropic.spot_intro Mist.kit q60 10 q21 245 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit q60 11 q20 245 rfl rfl
     have q70 := Tropic.Lin.radd Mist.kit q60 q21 (Tropic.Pack.spot (Nat.pow 245 10)) q68 q20 (Tropic.Pack.spot (Nat.pow 245 11)) q69 q18 (Tropic.Pack.spot (Nat.pow 245 9)) (Tropic.spot_intro Mist.kit q60 9 q18 245 rfl rfl)
       (Tropic.Op.subRow Mist.kit q18 q20)
     have q71 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 10)) (Tropic.Pack.spot (Nat.pow 245 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 9)))) q70
     have q72 := Tropic.spot_intro Mist.kit q60 12 q22 245 rfl rfl
     have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q60 4 q12 245 rfl rfl) _ _ q69 _ _ q72 rfl
     have q74 := Tropic.spot_intro Mist.kit q60 13 q25 245 rfl rfl
     have q75 := Tropic.spot_intro Mist.kit q60 14 q24 245 rfl rfl
     have q76 := Tropic.Lin.radd Mist.kit q60 q25 (Tropic.Pack.spot (Nat.pow 245 13)) q74 q24 (Tropic.Pack.spot (Nat.pow 245 14)) q75 q22 (Tropic.Pack.spot (Nat.pow 245 12)) q72 (Tropic.Op.subRow Mist.kit q22 q24)
     have q77 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 13)) (Tropic.Pack.spot (Nat.pow 245 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 12)))) q76
     have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q71) _ (Tropic.Lin.rzPlus _ _ _ q73 _ q77)
     have q79 := Tropic.spot_intro Mist.kit q60 17 q27 245 rfl rfl
     have q80 := Tropic.Lin.radd _ _ _ _ q75 _ _ (@Tropic.spot_intro _ q60 15 _ 245 rfl rfl) _ _ q79 rfl
     have q81 := Tropic.spot_intro Mist.kit q60 18 q30 245 rfl rfl
     have q82 := Tropic.spot_intro Mist.kit q60 19 q29 245 rfl rfl
     have q83 := Tropic.Lin.radd Mist.kit q60 q30 (Tropic.Pack.spot (Nat.pow 245 18)) q81 q29 (Tropic.Pack.spot (Nat.pow 245 19)) q82 q27 (Tropic.Pack.spot (Nat.pow 245 17)) q79 (Tropic.Op.subRow Mist.kit q27 q29)
     have q84 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 18)) (Tropic.Pack.spot (Nat.pow 245 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 17)))) q83
     have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 15 _ 245 rfl rfl) _ _ (@Tropic.spot_intro _ q60 16 _ 245 rfl rfl) _ _ q62 (@Mist.Rule.log_inv q6))) _
       (Tropic.Lin.rzPlus _ _ _ q80 _ q84)
     have q86 := Tropic.spot_intro Mist.kit q60 20 q32 245 rfl rfl
     have q87 := Tropic.spot_intro Mist.kit q60 21 q33 245 rfl rfl
     have q88 := Tropic.Lin.rscale Mist.kit q60 q32 (Tropic.Pack.spot (Nat.pow 245 20)) q86 q33 (Tropic.Pack.spot (Nat.pow 245 21)) q87 1 20 (Mist.Rule.log_pow q7 20)
     have q89 := Tropic.spot_intro Mist.kit q60 0 (Real.log q8) 245 rfl rfl
     have q90 := Tropic.spot_intro Mist.kit q60 22 q34 245 rfl rfl
     have q91 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q86 _ _ q89 _ _ q90 rfl)
     have q92 := Tropic.spot_intro Mist.kit q60 23 q37 245 rfl rfl
     have q93 := Tropic.spot_intro Mist.kit q60 24 q36 245 rfl rfl
     have q94 := Tropic.Lin.radd Mist.kit q60 q37 (Tropic.Pack.spot (Nat.pow 245 23)) q92 q36 (Tropic.Pack.spot (Nat.pow 245 24)) q93 q34 (Tropic.Pack.spot (Nat.pow 245 22)) q90 (Tropic.Op.subRow Mist.kit q34 q36)
     have q95 := Tropic.spot_intro Mist.kit q60 25 q38 245 rfl rfl
     have q96 := Tropic.Lin.radd _ _ _ _ q95 _ _ q93 _ _ q82 (Tropic.Op.subRow Mist.kit q29 q36)
     have q97 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 25)) (Tropic.Pack.spot (Nat.pow 245 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 19)))) q96
     have q98 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q88 _ q91) _ (Tropic.Lin.rzPlus _ _ _ q94 _ q97)
     have q99 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q66 _ q78) _ (Tropic.Lin.rzPlus _ _ _ q85 _ q98)
     have q100 := Tropic.spot_intro Mist.kit q60 26 q40 245 rfl rfl
     have q101 := Tropic.spot_intro Mist.kit q60 27 (Tropic.Op.sub Mist.kit q9 q40) 245 rfl rfl
     have q102 := Tropic.Lin.radd _ _ _ _ q101 _ _ q100 _ _ (Tropic.spot_intro Mist.kit q60 1 q9 245 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q40)
     have q103 := Tropic.spot_intro Mist.kit q60 28 (Tropic.Op.sub Mist.kit q42 (Real.log M)) 245 rfl rfl
     have q104 := Tropic.spot_intro Mist.kit q60 29 (Real.log M) 245 rfl rfl
     have q105 := Tropic.spot_intro Mist.kit q60 30 q42 245 rfl rfl
     have q106 := Tropic.Lin.radd Mist.kit q60 (Tropic.Op.sub Mist.kit q42 (Real.log M)) (Tropic.Pack.spot (Nat.pow 245 28)) q103 (Real.log M) (Tropic.Pack.spot (Nat.pow 245 29)) q104 q42 (Tropic.Pack.spot (Nat.pow 245 30)) q105
       (Tropic.Op.subRow Mist.kit q42 (Real.log M))
     have q107 := Tropic.Lin.rzTimes Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 28)) (Tropic.Pack.spot (Nat.pow 245 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 30)))) q106 13
     have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 q40 _ (@Tropic.spot_intro _ q60 26 q40 245 rfl rfl) q33 _ q87 1 4 (@Mist.Rule.log_pow q7 4))) _ (Tropic.Lin.rzPlus _ _ _ q102 _ q107)
     have q109 := Tropic.spot_intro Mist.kit q60 31 (Real.log q43) 245 rfl rfl
     have q110 := Tropic.spot_intro Mist.kit q60 32 q44 245 rfl rfl
     have q111 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q60 6 q16 245 rfl rfl) _ _ q109 _ _ q110 rfl
     have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 31 _ 245 rfl rfl) _ _ q104 1 3 (@Mist.Rule.log_pow M 3))) _ q111
     have q113 := Tropic.spot_intro Mist.kit q60 33 q47 245 rfl rfl
     have q114 := Tropic.spot_intro Mist.kit q60 34 q46 245 rfl rfl
     have q115 := Tropic.Lin.radd Mist.kit q60 q47 (Tropic.Pack.spot (Nat.pow 245 33)) q113 q46 (Tropic.Pack.spot (Nat.pow 245 34)) q114 q44 (Tropic.Pack.spot (Nat.pow 245 32)) q110 (Tropic.Op.subRow Mist.kit q44 q46)
     have q116 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 33)) (Tropic.Pack.spot (Nat.pow 245 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 32)))) q115
     have q117 := Tropic.spot_intro Mist.kit q60 36 (Real.log q48) 245 rfl rfl
     have q118 := Tropic.spot_intro Mist.kit q60 35 (Tropic.Op.sub Mist.kit (Real.log q48) q46) 245 rfl rfl
     have q119 := Tropic.Lin.radd _ _ _ _ q118 _ _ q114 _ _ q117 (Tropic.Op.subRow Mist.kit (Real.log q48) q46)
     have q120 := Tropic.Lin.rzPlus _ _ _ q112 _ (Tropic.Lin.rzPlus _ _ _ q116 _ q119)
     have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 37 _ 245 rfl rfl) q42 _ q105 1 12 (@Mist.Rule.log_pow q41 12))) _ (@Tropic.Lin.radd _ q60 _ _
       (@Tropic.spot_intro _ q60 16 _ 245 rfl rfl) _ _ (@Tropic.spot_intro _ q60 37 _ 245 rfl rfl) q50 _ (@Tropic.spot_intro _ q60 38 q50 245 rfl rfl) rfl)
     have q122 := Tropic.spot_intro Mist.kit q60 39 q53 245 rfl rfl
     have q123 := Tropic.spot_intro Mist.kit q60 40 q52 245 rfl rfl
     have q124 := Tropic.spot_intro Mist.kit q60 38 q50 245 rfl rfl
     have q125 := Tropic.Lin.radd Mist.kit q60 q53 (Tropic.Pack.spot (Nat.pow 245 39)) q122 q52 (Tropic.Pack.spot (Nat.pow 245 40)) q123 q50 (Tropic.Pack.spot (Nat.pow 245 38)) q124 (Tropic.Op.subRow Mist.kit q50 q52)
     have q126 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 39)) (Tropic.Pack.spot (Nat.pow 245 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 38)))) q125
     have q127 := Tropic.spot_intro Mist.kit q60 42 q55 245 rfl rfl
     have q128 := Tropic.spot_intro Mist.kit q60 41 (Tropic.Op.sub Mist.kit q55 q52) 245 rfl rfl
     have q129 := Tropic.Lin.radd _ _ _ _ q128 _ _ q123 _ _ q127 (Tropic.Op.subRow Mist.kit q55 q52)
     have q130 := Tropic.Lin.rzPlus _ _ _ q121 _ (Tropic.Lin.rzPlus _ _ _ q126 _ q129)
     have q131 := Tropic.spot_intro Mist.kit q60 44 q56 245 rfl rfl
     have q132 := Tropic.Lin.radd _ _ _ _ q105 _ _ q127 _ _ q131 rfl
     have q133 := Tropic.spot_intro Mist.kit q60 43 (Tropic.Op.sub Mist.kit (Real.log M) q33) 245 rfl rfl
     have q134 := Tropic.Lin.radd _ _ _ _ q133 _ _ q87 _ _ q104 (Tropic.Op.subRow Mist.kit (Real.log M) q33)
     have q135 := Tropic.Lin.rzTimes Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 43)) (Tropic.Pack.spot (Nat.pow 245 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 29)))) q134 16
     have q136 := Tropic.spot_intro Mist.kit q60 45 q59 245 rfl rfl
     have q137 := Tropic.spot_intro Mist.kit q60 46 q58 245 rfl rfl
     have q138 := Tropic.Lin.radd Mist.kit q60 q59 (Tropic.Pack.spot (Nat.pow 245 45)) q136 q58 (Tropic.Pack.spot (Nat.pow 245 46)) q137 q56 (Tropic.Pack.spot (Nat.pow 245 44)) q131 (Tropic.Op.subRow Mist.kit q56 q58)
     have q139 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 45)) (Tropic.Pack.spot (Nat.pow 245 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 44)))) q138
     have q140 := Tropic.spot_intro Mist.kit q60 47 (Tropic.Op.sub Mist.kit q17 q58) 245 rfl rfl
     have q141 := Tropic.Lin.radd _ _ _ _ q140 _ _ q137 _ _ (Tropic.spot_intro Mist.kit q60 8 q17 245 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q58)
     have q142 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q135 _ q132) _ (Tropic.Lin.rzPlus _ _ _ q139 _ q141)
     have q143 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q108 _ q120) _ (Tropic.Lin.rzPlus _ _ _ q130 _ q142)
     have q144 := Tropic.Lin.ofZero _ _ true q38 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q143)
     have q145 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q146 := Tropic.Lin.times Mist.kit q60 true q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7))) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q62 q145) 2
     have q147 := Tropic.Lin.plus Mist.kit q60 true q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 0)) (Tropic.Pack.spot (Nat.pow 245 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 3)) (Tropic.Pack.spot (Nat.pow 245 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 245 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 5)) (Tropic.Pack.spot (Nat.pow 245 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 8)) (Tropic.Pack.spot (Nat.pow 245 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 245 10)) (Tropic.Pack.spot (Nat.pow 245 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 4))
       (Tropic.Pack.spot (Nat.pow 245 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 13)) (Tropic.Pack.spot (Nat.pow 245 14)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 15)) (Tropic.Pack.spot (Nat.pow 245 16)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 14)) (Tropic.Pack.spot (Nat.pow 245 15))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 245 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 18)) (Tropic.Pack.spot (Nat.pow 245 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 17))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 21)) 20))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 245 20)) (Tropic.Pack.spot (Nat.pow 245 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 23))
       (Tropic.Pack.spot (Nat.pow 245 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 25)) (Tropic.Pack.spot (Nat.pow 245 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 19))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 26)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 21)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 27)) (Tropic.Pack.spot (Nat.pow 245 26))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 245 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 28)) (Tropic.Pack.spot (Nat.pow 245 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 30)))) 13))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 29)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 245 6)) (Tropic.Pack.spot (Nat.pow 245 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 245 33)) (Tropic.Pack.spot (Nat.pow 245 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 35)) (Tropic.Pack.spot (Nat.pow 245 34)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 37)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 30)) 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 16)) (Tropic.Pack.spot (Nat.pow 245 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 38)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 39)) (Tropic.Pack.spot (Nat.pow 245 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 38))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 41)) (Tropic.Pack.spot (Nat.pow 245 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 42)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 43)) (Tropic.Pack.spot (Nat.pow 245 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 29)))) 16) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 30))
       (Tropic.Pack.spot (Nat.pow 245 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 44))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 45)) (Tropic.Pack.spot
       (Nat.pow 245 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 44))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 47)) (Tropic.Pack.spot (Nat.pow 245 46))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 245 8))))))))) q144 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7))) 2) q146
     let q150 : ℝ := Tropic.Op.sub Mist.kit q28 q35
     have q154 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) L.c
     have q155 := Tropic.Step.inv_good Mist.kit L.c q8 rfl true true
     have q157 := fun (q153 : ¬Tropic.Good Mist.kit true false q8) => @Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q154 (@pos E _ j qi1 H w P L) (Iff.mp q155 (Tropic.Step.sign_cover _ _ q153))
     have q158 := Tropic.Step.prod_sign Mist.kit q31 q8 q35 (Tropic.Op.divRow Mist.kit q31 L.c) false false (Tropic.Step.pow_even Mist.kit q7 q31 10 rfl) (Classical.byContradiction q157)
     have q160 := Tropic.Step.inv_good Mist.kit q6 q26 rfl true false
     have q161 := Iff.mpr q160 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q181 := Tropic.Step.inv_good Mist.kit q6 q26 rfl true true
     have q182 := Tropic.Step.inv_good Mist.kit q6 q26 rfl false false
     have q190 := @Iff.mp (1 ≤ q5 * M ^ 3 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 q45)) (Tropic.Op.leSub Mist.kit q48 q45) (far _ hx)
     have q191 := Tropic.Step.inv_good Mist.kit q5 q14 rfl true false
     let q196 := Model.rho E.toModel w H.b
     have q197 := @Iff.mp (q196 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q196 q48)) (Tropic.Op.leSub Mist.kit q196 q48) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q199 := fun (q195 : ¬Tropic.Good Mist.kit true false q48) => Mist.Rule.bridge_np q196 q48 true q197 q195 (@And.left _ _ (@Model.rho_basic _ w _))
     have q200 := @Iff.mp (1 ≤ q41) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 q41)) (Tropic.Op.leSub Mist.kit q48 q41) (And.left (Geo.slack_basic E w))
     have q202 := fun (q194 : ¬Tropic.Good Mist.kit true false q41) => Mist.Rule.bridge_np q48 q41 true q200 q194 (Classical.byContradiction q199)
     have q203 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q41 M)) (Tropic.Op.leSub Mist.kit q41 M) (@Budget.slack _ _ _ qi1 _ _ _ _ h)
     have q205 := fun (q193 : ¬Tropic.Good Mist.kit true false M) => Mist.Rule.bridge_np q41 M true q203 q193 (Classical.byContradiction q202)
     have q206 := Iff.mpr (Tropic.Step.pow_odd Mist.kit M q43 1 rfl false) (Classical.byContradiction q205)
     have q207 := Tropic.Step.inv_good Mist.kit q5 q14 rfl true true
     have q210 := fun (q192 : ¬Tropic.Good Mist.kit true false q14) => have q208 := (Tropic.Step.prod_sign _ _ _ q45 (@Eq.refl ℝ q45) _ _ (Iff.mp q207 (Tropic.Step.sign_cover _ _ q192)) q206 :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q45 true q190 q208) :)
     have q211 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
     have q212 := @le_self_pow₀ _ _ _ _ _ Real.instZeroLEOneClass q211 (@Budget.one _ _ _ _ qi1 _ _ _ h) (LT.lt.ne' (@j_pos E _ j qi1 H))
     have q213 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q7)) (Tropic.Op.leSub Mist.kit M q7) q212
     have q219 := fun (q189 : Tropic.Good Mist.kit false false q31) => have q214 := (@Iff.mp (Tropic.Good Mist.kit false false q31) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q31 19 rfl) q189 :);
       have q215 := (Mist.Rule.bridge_nn M q7 true q213 (Tropic.Step.of_zero Mist.kit q7 true q214) :); have q216 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit M q43 1 rfl true) q215 :); have q217 := (Tropic.Step.prod_sign _ _ _ q45 rfl _ _
       (Iff.mp q191 (Classical.byContradiction q210)) q216 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q45 true q190 q217) :)
     have q223 := fun (q220 : Tropic.Good Mist.kit false false q8) => have q221 := (Iff.mp q155 (Tropic.Step.of_zero Mist.kit q8 true q220) :); (@Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q154 (@pos E _ j qi1 H w P L) q221 :)
     have q224 := Tropic.Step.prod_nz Mist.kit q31 q8 q35 (Tropic.Op.divRow Mist.kit q31 L.c) q219 q223
     have q225 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q31 L.c) q224
     have q226 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ q92 (Tropic.Step.of_zero Mist.kit q37 true q225)
     let q231 := Model.rho E.toModel w q4
     let q232 : ℝ := Tropic.Op.mul Mist.kit q41 q5
     have q233 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q231 q232)) (Tropic.Op.leSub Mist.kit q231 q232) (And.right (Geo.delta_compare E w q4))
     let q235 : ℝ := Tropic.Op.mul Mist.kit q41 q231
     have q237 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q235)) (Tropic.Op.leSub Mist.kit q5 q235) (@And.left _ _ (Geo.delta_compare E w q4))
     have q240 := fun (q230 : Tropic.Good Mist.kit false false q41) => have q234 := (Tropic.Step.prod_sign _ _ _ q232 rfl _ _ (Tropic.Step.of_zero Mist.kit q41 true q230) (Iff.mp q191 (Classical.byContradiction q210)) :);
       have q236 := (Tropic.Step.prod_sign Mist.kit q41 q231 q235 (@Eq.refl ℝ q235) false true (Classical.byContradiction q202) (Mist.Rule.bridge_nn q231 q232 true q233 q234) :); have q238 := (Tropic.Step.prod_sign Mist.kit q5 q43 q45
       (@Eq.refl ℝ q45) true false (Mist.Rule.bridge_nn q5 q235 true q237 q236) q206 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q45 true q190 q238) :)
     let q247 : ℝ := Tropic.Op.mul Mist.kit q41 q3
     have q248 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q54 q247)) (Tropic.Op.leSub Mist.kit q54 q247) (@And.right _ _ (@Geo.delta_compare E w _))
     have q250 := fun (q246 : ¬Tropic.Good Mist.kit true false q247) => Mist.Rule.bridge_np q54 q247 true q248 q246 (And.left (Model.rho_basic E.toModel w (X - P)))
     have q259 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q39)) (Tropic.Op.leSub Mist.kit q2 q39) hb
     have q268 := fun (q263 : Tropic.Good Mist.kit true true q41) => have q264 := (Tropic.Step.prod_sign _ _ _ q232 rfl _ _ q263 (Iff.mp q191 (Classical.byContradiction q210)) :); have q265 := (Tropic.Step.prod_sign Mist.kit q41 q231 q235
       (@Eq.refl ℝ q235) false true (Classical.byContradiction q202) (Mist.Rule.bridge_nn q231 q232 true q233 q264) :); have q266 := (Tropic.Step.prod_sign Mist.kit q5 q43 q45 (@Eq.refl ℝ q45) true false
       (Mist.Rule.bridge_nn q5 q235 true q237 q265) q206 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q45 true q190 q266) :)
     have q269 := Tropic.Lin.ofGood _ _ true q38 true _ _ q103 (Mist.Rule.bridge_lr q41 M false q203 q268)
     have q270 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 28))) q269 13
     have q272 := Tropic.Step.inv_good Mist.kit q5 q14 rfl false false
     have q282 := fun (q277 : Tropic.Good Mist.kit false false q43) => have q278 := (@Iff.mp (Tropic.Good Mist.kit false false q43) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q43 2 rfl) q277 :);
       have q279 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit M q43 1 rfl true) (Tropic.Step.of_zero Mist.kit M true q278) :); have q280 := (Tropic.Step.prod_sign _ _ _ q45 rfl _ _ (Iff.mp q191 (Classical.byContradiction q210)) q279 :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q45 true q190 q280) :)
     have q286 := Tropic.Step.of_zero Mist.kit (Real.log q48) false Real.log_one
     have q287 := Mist.Rule.bridge_lr q48 q45 false q190 (Tropic.Step.pos_one Mist.kit)
     have q288 := Tropic.Lin.ofGood _ _ true q38 true _ _ q118 q287
     have q289 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 245 36)) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q117 q286) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 35))) q288
     have q295 := Tropic.Step.pow_zero_link Mist.kit q41 q49 11 rfl
     have q301 := fun (q294 : Tropic.Good Mist.kit false false q49) => have q296 := (@Iff.mp (Tropic.Good Mist.kit false false q49) (Tropic.Good Mist.kit false false q41) q295 q294 :); have q297 := (Tropic.Step.prod_sign _ _ _ q232 rfl _ _
       (Tropic.Step.of_zero Mist.kit q41 true q296) (Iff.mp q191 (Classical.byContradiction q210)) :); have q298 := (Tropic.Step.prod_sign Mist.kit q41 q231 q235 (@Eq.refl ℝ q235) false true (Classical.byContradiction q202)
       (Mist.Rule.bridge_nn q231 q232 true q233 q297) :); have q299 := (Tropic.Step.prod_sign Mist.kit q5 q43 q45 (@Eq.refl ℝ q45) true false (Mist.Rule.bridge_nn q5 q235 true q237 q298) q206 :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q45 true q190 q299) :)
     have q306 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q57)) (Tropic.Op.leSub Mist.kit q3 q57) (@And.left _ _ (@Geo.delta_compare E w _))
     have q311 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q54 q51)) (Tropic.Op.leSub Mist.kit q54 q51) hu'
     have q317 := fun (q314 : Tropic.Good Mist.kit true true M) => have q315 := (Tropic.Step.prod_sign _ _ _ q45 rfl _ _ (Iff.mp q191 (Classical.byContradiction q210)) (@Iff.mpr _ _ (Tropic.Step.pow_odd Mist.kit M q43 1 rfl true) q314) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q45 true q190 q315) :)
     have q318 := Tropic.Lin.ofGood Mist.kit q60 true q38 true (Tropic.Op.sub Mist.kit (Real.log M) q33) (Tropic.Pack.spot (Nat.pow 245 43)) q133 (Mist.Rule.bridge_lr M q7 false q213 q317)
     have q319 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 43))) q318 16
     have q339 := fun (q337 : Tropic.Good Mist.kit true true q35) => Tropic.Step.prod_nz Mist.kit q31 q8 q35 (Tropic.Op.divRow Mist.kit q31 L.c) q219 q223 (Tropic.Step.sign_zero _ _ q158 q337)
     have q341 := fun (q1 : (¬L.c⁻¹ * q2 * (q3 / q5) * q6⁻¹ ≤ q7 ^ 20 / L.c :)) => have q152 := (fun (q149 : Tropic.Good Mist.kit true true q150) => have q151 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q150)
       (Tropic.Op.leSub Mist.kit q28 q35) q149 :); (q1 q151 :) :); have q163 := (fun (q148 : Tropic.Good Mist.kit false false q11) => have q159 := (Tropic.Step.prod_left Mist.kit q11 q19 q23 (@Eq.refl ℝ q23) q148 :);
       have q162 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q28) _ _ (Tropic.Step.of_zero Mist.kit q23 true q159) q161 :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q162 :) :); have q164 := (Tropic.Step.of_zero Mist.kit q13 false
       (Mist.Rule.log_mul _ _ _ rfl q163) :); have q165 := (Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro Mist.kit q60 3 q13 245 rfl rfl) q164 :); have q169 := (fun (q166 : Tropic.Good Mist.kit false false q19) =>
       have q167 := (Tropic.Step.prod_right Mist.kit q11 q19 q23 (@Eq.refl ℝ q23) q166 :); have q168 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Tropic.Step.of_zero Mist.kit q23 true q167) q161 :);
       (Mist.Rule.bridge_pn q28 q35 false q152 q158 q168 :) :); have q170 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q5) q169 :); have q171 := (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q68
       (Tropic.Step.of_zero Mist.kit q21 false q170) :); have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 245 3)) q165 (Tropic.Pack.spot (Nat.pow 245 10)) q171 :); have q175 := (fun
       (q173 : Tropic.Good Mist.kit false false q23) => have q174 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Tropic.Step.of_zero Mist.kit q23 true q173) q161 :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q174 :) :);
       have q176 := (Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q175) :); have q180 := (fun (q178 : ¬Tropic.Good Mist.kit true false q23) => have q179 := (Tropic.Step.prod_sign _ _ _ _ rfl true _
       (Tropic.Step.sign_cover _ _ q178) q161 :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q179 :) :); have q185 := (fun (q177 : Tropic.Good Mist.kit false false q26) => have q183 := (Tropic.Step.of_zero Mist.kit q6 true
       (Iff.mp q182 q177) :); have q184 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q180) (Iff.mpr q181 q183) :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q184 :) :);
       have q186 := (Tropic.Step.prod_nz Mist.kit q23 q26 q28 (@Eq.refl ℝ q28) q175 q185 :); have q187 := (Tropic.Step.of_zero Mist.kit q30 false (Mist.Rule.log_mul _ _ _ rfl q186) :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 245 13)) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q74 q176) (Tropic.Pack.spot (Nat.pow 245 18)) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q81 q187) :); have q245 := (fun (q241 : Tropic.Good Mist.kit false false q3) =>
       have q242 := (Tropic.Step.prod_left Mist.kit q3 q14 q19 (Tropic.Op.divRow Mist.kit q3 q5) q241 :); have q243 := (Tropic.Step.prod_right Mist.kit q11 q19 q23 (@Eq.refl ℝ q23) q242 :);
       have q244 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Tropic.Step.of_zero Mist.kit q23 true q243) q161 :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q244 :) :); have q254 := (fun (q229 : ¬Tropic.Good Mist.kit true false q3) =>
       have q251 := (Tropic.Step.prod_sign _ _ q3 q247 rfl _ true (Classical.byContradiction q202) (Tropic.Step.sign_cover _ _ q229) :); have q252 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q250) q251 :);
       (Tropic.Step.prod_nz Mist.kit q41 q3 q247 rfl q240 q245 q252 :) :); have q255 := (Tropic.Step.prod_sign _ _ _ q19 (Tropic.Op.divRow Mist.kit q3 q5) _ _ (Classical.byContradiction q254) (Classical.byContradiction q210) :);
       have q258 := (fun (q227 : Tropic.Good Mist.kit true true q2) => have q228 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q157) q227 :); have q256 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q228 q255 :);
       have q257 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q256 q161 :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q257 :) :); have q260 := (Tropic.Lin.ofGood _ _ true q38 true _ _ q101 (Mist.Rule.bridge_lr q2 q39 false q259 q258) :);
       have q261 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 23))) q226 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 27))) q260 :); have q262 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q147 _ q172) _ (Tropic.Lin.plus _ _ _ _ _ q188 _ q261) :); have q276 := (fun (q271 : Tropic.Good Mist.kit false false q5) => have q273 := (Tropic.Step.prod_right Mist.kit q3 q14 q19
       (Tropic.Op.divRow Mist.kit q3 q5) (Iff.mpr q272 q271) :); have q274 := (Tropic.Step.prod_right Mist.kit q11 q19 q23 (@Eq.refl ℝ q23) q273 :); have q275 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _
       (Tropic.Step.of_zero Mist.kit q23 true q274) q161 :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q275 :) :); have q283 := (Tropic.Step.prod_nz Mist.kit q5 q43 q45 rfl q276 q282 :);
       have q284 := (Tropic.Step.of_zero Mist.kit q47 false (Mist.Rule.log_mul _ _ _ rfl q283) :); have q285 := (Tropic.Lin.plus _ _ _ _ _ q270 (Tropic.Pack.spot (Nat.pow 245 33)) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q113 q284) :);
       have q293 := (fun (q290 : Tropic.Good Mist.kit false false q6) => have q291 := (Iff.mpr q181 (Tropic.Step.of_zero Mist.kit q6 true q290) :); have q292 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q28) _ _
       (Classical.byContradiction q180) q291 :); (Mist.Rule.bridge_pn q28 q35 false q152 q158 q292 :) :); have q302 := (Tropic.Step.prod_nz Mist.kit q6 q49 q51 rfl q293 q301 :); have q303 := (Tropic.Step.of_zero Mist.kit q53 false
       (Mist.Rule.log_mul _ _ _ rfl q302) :); have q310 := (fun (q304 : Tropic.Good Mist.kit true true q54) => have q305 := (Tropic.Step.prod_sign _ _ _ q57 rfl _ _ (Classical.byContradiction q202) q304 :);
       have q307 := (Tropic.Step.prod_sign Mist.kit q41 q3 q247 (@Eq.refl ℝ q247) false true (Classical.byContradiction q202) (Mist.Rule.bridge_nn q3 q57 true q306 q305) :); have q308 := (Tropic.Step.sign_zero _ _
       (Classical.byContradiction q250) q307 :); (Tropic.Step.prod_nz Mist.kit q41 q3 q247 rfl q240 q245 q308 :) :); have q312 := (Tropic.Lin.ofGood _ _ true q38 true _ _ q128 (Mist.Rule.bridge_lr q54 q51 false q311 q310) :);
       have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 245 39)) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q122 q303) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 41))) q312 :); have q325 := (fun
       (q320 : Tropic.Good Mist.kit false false q54) => have q321 := (Tropic.Step.prod_sign _ _ _ q57 rfl _ _ (Classical.byContradiction q202) (Tropic.Step.of_zero Mist.kit q54 true q320) :);
       have q322 := (Tropic.Step.prod_sign Mist.kit q41 q3 q247 (@Eq.refl ℝ q247) false true (Classical.byContradiction q202) (Mist.Rule.bridge_nn q3 q57 true q306 q321) :); have q323 := (Tropic.Step.sign_zero _ _
       (Classical.byContradiction q250) q322 :); (Tropic.Step.prod_nz Mist.kit q41 q3 q247 rfl q240 q245 q323 :) :); have q326 := (Tropic.Step.prod_nz Mist.kit q41 q54 q57 rfl q240 q325 :);
       have q327 := (Tropic.Step.of_zero Mist.kit q59 false (Mist.Rule.log_mul _ _ _ rfl q326) :); have q332 := (fun (q328 : Tropic.Good Mist.kit true true q3) => have q329 := (Tropic.Step.prod_sign _ _ _ q247 rfl _ _
       (Classical.byContradiction q202) q328 :); have q330 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q250) q329 :); (Tropic.Step.prod_nz Mist.kit q41 q3 q247 rfl q240 q245 q330 :) :);
       have q333 := (Tropic.Lin.ofGood _ _ true q38 true _ _ q140 (Mist.Rule.bridge_lr q3 q57 false q306 q332) :); have q334 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 245 45)) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q136 q327)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 47))) q333 :); have q335 := (Tropic.Lin.plus _ _ _ _ _ q313 _ (Tropic.Lin.plus _ _ _ _ _ q319 _ q334) :); have q336 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q285 _ q289) _ q335 :); (Tropic.Lin.finish Mist.kit q60 true q38 true (Tropic.Pack.spot (Nat.pow 245 25)) (@Tropic.spot_intro _ _ 25 _ 245 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 0)) (Tropic.Pack.spot
                                                             (Nat.pow 245 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 3))
                                                             (Tropic.Pack.spot (Nat.pow 245 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 245 5)) (Tropic.Pack.spot (Nat.pow 245 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 8)) (Tropic.Pack.spot (Nat.pow 245 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 10)) (Tropic.Pack.spot (Nat.pow 245 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 9)))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 4)) (Tropic.Pack.spot (Nat.pow 245 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 12))))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 13)) (Tropic.Pack.spot (Nat.pow 245 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 245 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 15)) (Tropic.Pack.spot
                                                             (Nat.pow 245 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 14))
                                                             (Tropic.Pack.spot (Nat.pow 245 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 245 18)) (Tropic.Pack.spot (Nat.pow 245 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 21)) 20))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 20)) (Tropic.Pack.spot (Nat.pow 245 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 22)))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 23)) (Tropic.Pack.spot (Nat.pow 245 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 22))))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 25)) (Tropic.Pack.spot (Nat.pow 245 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 245 19))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 26)) 1)
                                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 21)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 27))
                                                             (Tropic.Pack.spot (Nat.pow 245 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 245 28)) (Tropic.Pack.spot (Nat.pow 245 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 30)))) 13))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 29)) 3)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 6)) (Tropic.Pack.spot (Nat.pow 245 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 32))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 33)) (Tropic.Pack.spot (Nat.pow 245 34))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 245 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 35)) (Tropic.Pack.spot (Nat.pow 245 34))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 245 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 37)) 1)
                                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 245 30)) 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 16)) (Tropic.Pack.spot
                                                             (Nat.pow 245 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 38))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 245 39)) (Tropic.Pack.spot (Nat.pow 245 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 245 41)) (Tropic.Pack.spot (Nat.pow 245 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 42)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 43)) (Tropic.Pack.spot (Nat.pow 245 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 29)))) 16)
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 30)) (Tropic.Pack.spot (Nat.pow 245 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 44)))))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 45)) (Tropic.Pack.spot (Nat.pow 245 46))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 245 44))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 47)) (Tropic.Pack.spot (Nat.pow 245 46))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 245 8))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 3))
                                                             (Tropic.Pack.spot (Nat.pow 245 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 13)) (Tropic.Pack.spot (Nat.pow 245 18))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 28))) 13) (Tropic.Pack.spot (Nat.pow 245 33))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 36))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 39)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 245 41)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 43))) 16) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 245 45))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 245 47)))))))) (Tropic.Lin.plus _ _ _ _ _ q262 _ q336) 0 (@Tropic.checked _ q60 _ 245 rfl rfl)
                                                             (Mist.Rule.bridge_s q28 q35 false q152 q339) :)
     exact Classical.byContradiction q341)
  · intro X hx
    rcases eq_or_ne X P with e|e
    · rw [e]; exact hj.inv.reg
    rw [mul_inv]
    have ne : X ≠ P+H.α := by
      intro eq; have := far X hx; norm_num [eq] at this
    exact (L.inv (h.of_mem hx).clear ne).times
      (param_jump (P := P) (h.tiny.lt hx) e).inv.reg

set_option maxHeartbeats 4000000 in
lemma localize (h : H.Budget w P M) (hm : 1 < M) (hp : 1 ≤ E.rho w P * M ^ 16) :
    (h.disk.recenter 0).Holds (L.g / pole E j) (L.c * (M ^ j) ^ 56) := by
  have ne : P ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                         have q4 := And.right (And.right (Model.rho_basic E.toModel w P))
                         let q5 := Tropic.Op.mul Mist.kit (Model.rho E.toModel w P) (Tropic.Op.pow Mist.kit M 16)
                         have q8 := fun (q1 : ¬P ≠ 0) => have q3 := (fun (q2 : ¬P = 0) => q1 (Iff.mpr (Iff.refl (¬P = 0)) q2) :); have q6 := (Tropic.Step.prod_left Mist.kit (Model.rho E.toModel w P) (Tropic.Op.pow Mist.kit M 16) q5 rfl
                           (Iff.mpr q4 (Classical.byContradiction q3)) :); have q7 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) hp) (Tropic.Step.of_zero _ _ true q6) :);
                           (Tropic.Step.pos_one _ q7 :)
                         exact Classical.byContradiction q8)
  let D := h.disk.recenter 0
  have hr X (hx : X ∈ D) : E.rho w X < (M ^ 32)⁻¹ := by
    simpa [Disk.mem_iff,D] using hx
  have far X (hx : X ∈ D) : 1 ≤ E.delta w (X-P) * M ^ 18 := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := E.delta w (X - P)
     let q3 := q2 * M ^ 18
     let q4 : ℝ := Tropic.Op.pow Mist.kit M 32
     let q5 : ℝ := Tropic.Op.inv Mist.kit q4
     let q6 := Real.log q5
     let q7 := Model.rho E.toModel w X
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     let q10 : ℝ := Tropic.Op.pow Mist.kit M 16
     let q11 := Model.rho E.toModel w P
     let q12 := Real.log q11
     let q13 : ℝ := Tropic.Op.add Mist.kit q12 (Real.log q10)
     let q14 : ℝ := Tropic.Op.mul Mist.kit q11 q10
     let q15 := Real.log q14
     let q16 : ℝ := Tropic.Op.sub Mist.kit q13 q15
     let q17 : ℝ := Tropic.Step.one Mist.kit
     let q18 := Geo.slack E w
     let q19 := Real.log q18
     have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q21 := World.loss w 2
     let q22 := Real.log q21
     let q23 := Model.rho E.toModel w (X - P)
     let q24 : ℝ := Tropic.Op.sup Mist.kit q7 q23
     let q25 := Real.log q24
     let q26 : ℝ := Tropic.Op.sub Mist.kit q25 q8
     let q27 : ℝ := Tropic.Op.add Mist.kit q22 q25
     let q28 : ℝ := Tropic.Op.mul Mist.kit q21 q24
     let q29 := Real.log q28
     let q30 : ℝ := Tropic.Op.sub Mist.kit q27 q29
     let q31 : ℝ := Tropic.Op.pow Mist.kit M 18
     let q32 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) (Real.log q31)
     let q33 : ℝ := Tropic.Op.mul Mist.kit q2 q31
     let q34 := Real.log q33
     let q35 : ℝ := Tropic.Op.sub Mist.kit q32 q34
     let q36 : ℝ := Tropic.Op.sub Mist.kit (Real.log q17) q34
     let q37 : ℝ := Tropic.Op.add Mist.kit q19 (Real.log q2)
     let q38 : ℝ := Tropic.Op.mul Mist.kit q18 q2
     let q39 := Real.log q38
     let q40 : ℝ := Tropic.Op.sub Mist.kit q37 q39
     let q41 := Real.log q23
     let q42 : ℝ := Tropic.Op.sub Mist.kit q25 q41
     let q43 : (Tropic.Basis Mist.kit) := { base := 2407, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log M)
                                              (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 6 (fun h =>
                                              Real.log q10) (Tropic.fork Mist.kit 7 (fun h => q12) fun h => q13)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q16) fun h => q15)
                                              (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) q15) fun h => Real.log q17)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit q19
                                              (Real.log M)) fun h => q19) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q17)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q22 q19) fun h => q22)))))
                                              (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 20 (fun h => q27) fun h => q30))
       (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => q29) fun h => Tropic.Op.sub Mist.kit q12 q29) (Tropic.fork Mist.kit 24 (fun h => Real.log q31) (Tropic.fork Mist.kit 25 (fun h => Real.log q2) fun h => q32))))
       (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => q35) fun h => q34) (Tropic.fork Mist.kit 29 (fun h => q36) fun h => q37)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => q40) fun h =>
       q39) (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.sub Mist.kit q41 q39) (Tropic.fork Mist.kit 34 (fun h => q41) fun h => q42))))) }
     have q44 := Tropic.spot_intro Mist.kit q43 0 (Real.log q4) 2407 rfl rfl
     have q45 := Tropic.spot_intro Mist.kit q43 3 (Tropic.Step.zero Mist.kit) 2407 rfl rfl
     have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q43 2 q6 2407 rfl rfl) _ _ q44 _ _ q45 (Mist.Rule.log_inv q4)
     have q47 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q46) 17
     have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q43 4 q9 2407 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q43 5 q8 2407 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q43 2 q6 2407 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q49 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) 17
     have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 2407 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 2407 rfl rfl) 1 32 (@Mist.Rule.log_pow M 32)) 17) _
       (Tropic.Lin.rzPlus _ _ _ q47 _ q49)
     have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q43 _ (@Tropic.Lin.rscale _ q43 _ _ (@Tropic.spot_intro _ q43 6 _ 2407 rfl rfl) _ _ (@Tropic.spot_intro _ q43 1 _ 2407 rfl rfl) 1 16 (@Mist.Rule.log_pow M 16))) 32
     have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzTimes _ q43 _ (@Tropic.Lin.radd _ q43 q12 _ (@Tropic.spot_intro _ q43 7 q12 2407 rfl rfl) _ _ (@Tropic.spot_intro _ q43 6 _ 2407 rfl rfl) q13 _
       (@Tropic.spot_intro _ q43 8 q13 2407 rfl rfl) rfl) 32)
     have q53 := Tropic.spot_intro Mist.kit q43 9 q16 2407 rfl rfl
     have q54 := Tropic.spot_intro Mist.kit q43 10 q15 2407 rfl rfl
     have q55 := Tropic.spot_intro Mist.kit q43 8 q13 2407 rfl rfl
     have q56 := Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q55 (Tropic.Op.subRow Mist.kit q13 q15)
     have q57 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q56) 32
     have q58 := Tropic.spot_intro Mist.kit q43 12 (Real.log q17) 2407 rfl rfl
     have q59 := Tropic.spot_intro Mist.kit q43 11 (Tropic.Op.sub Mist.kit (Real.log q17) q15) 2407 rfl rfl
     have q60 := Tropic.Lin.radd _ _ _ _ q59 _ _ q54 _ _ q58 (Tropic.Op.subRow Mist.kit (Real.log q17) q15)
     have q61 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzTimes _ _ _ q60 32)
     have q62 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q61)
     have q63 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q43 15 _ 2407 rfl rfl) _ _ q58 _ _ (Tropic.spot_intro Mist.kit q43 5 q8 2407 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q17))
     have q64 := Tropic.spot_intro Mist.kit q43 14 q19 2407 rfl rfl
     have q65 := Tropic.spot_intro Mist.kit q43 17 q22 2407 rfl rfl
     have q66 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q43 16 _ 2407 rfl rfl) _ _ q64 _ _ q65 (Tropic.Op.subRow Mist.kit q22 q19)
     have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q63 15) _ (Tropic.Lin.rzTimes _ _ _ q66 32)
     have q68 := Tropic.spot_intro Mist.kit q43 13 (Tropic.Op.sub Mist.kit q19 (Real.log M)) 2407 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit q43 1 (Real.log M) 2407 rfl rfl
     have q70 := Tropic.Lin.radd _ _ _ _ q68 _ _ q69 _ _ q64 (Tropic.Op.subRow Mist.kit q19 (Real.log M))
     have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q70 32) _ q67
     have q72 := Tropic.spot_intro Mist.kit q43 18 q26 2407 rfl rfl
     have q73 := Tropic.spot_intro Mist.kit q43 19 q25 2407 rfl rfl
     have q74 := Tropic.Lin.radd Mist.kit q43 q26 (Tropic.Pack.spot (Nat.pow 2407 18)) q72 q8 (Tropic.Pack.spot (Nat.pow 2407 5)) (Tropic.spot_intro Mist.kit q43 5 q8 2407 rfl rfl) q25 (Tropic.Pack.spot (Nat.pow 2407 19)) q73
       (Tropic.Op.subRow Mist.kit q25 q8)
     have q75 := Tropic.Lin.rzTimes Mist.kit q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 18)) (Tropic.Pack.spot (Nat.pow 2407 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 19)))) q74 32
     have q76 := Tropic.spot_intro Mist.kit q43 20 q27 2407 rfl rfl
     have q77 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q65 _ _ q73 _ _ q76 rfl) 32
     have q78 := Tropic.spot_intro Mist.kit q43 21 q30 2407 rfl rfl
     have q79 := Tropic.spot_intro Mist.kit q43 22 q29 2407 rfl rfl
     have q80 := Tropic.Lin.radd _ _ _ _ q78 _ _ q79 _ _ q76 (Tropic.Op.subRow Mist.kit q27 q29)
     have q81 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q80) 32
     have q82 := Tropic.spot_intro Mist.kit q43 7 q12 2407 rfl rfl
     have q83 := Tropic.spot_intro Mist.kit q43 23 (Tropic.Op.sub Mist.kit q12 q29) 2407 rfl rfl
     have q84 := Tropic.Lin.radd _ _ _ _ q83 _ _ q79 _ _ q82 (Tropic.Op.subRow Mist.kit q12 q29)
     have q85 := Tropic.Lin.rzPlus _ _ _ q81 _ (Tropic.Lin.rzTimes _ _ _ q84 32)
     have q86 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q77) _ q85
     have q87 := Tropic.Lin.rzPlus _ _ _ q62 _ (Tropic.Lin.rzPlus _ _ _ q71 _ q86)
     have q88 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q89 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q45 q88) 17
     have q90 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q87) _ q89
     have q91 := Tropic.Step.of_zero Mist.kit (Real.log q17) false Real.log_one
     have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 2407 12)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q58 q91) 17
     have q95 := @Iff.mp (1 ≤ q11 * M ^ 16 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q14)) (Tropic.Op.leSub Mist.kit q17 q14) hp
     have q97 := fun (q93 : Tropic.Good Mist.kit false false q11) => have q94 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 (@Eq.refl ℝ q14) true false (Tropic.Step.of_zero Mist.kit q11 true q93)
       (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q94) :)
     let q100 : ℝ := Tropic.Op.sub Mist.kit q5 q7
     have q103 := fun (q99 : Tropic.Good Mist.kit true true q100) => have q101 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q100) (Tropic.Op.leSub Mist.kit q5 q7) q99 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q7 q5) (hr _ hx) q101 :)
     have q104 := Tropic.Step.inv_good Mist.kit q4 q5 (@Eq.refl ℝ q5) true true
     have q109 := fun (q98 : Tropic.Good Mist.kit false false q10) => have q105 := (@Iff.mp (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q10 15 rfl) q98 :);
       have q106 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q4 31 rfl) q105 :); have q107 := (Iff.mpr q104 (Tropic.Step.of_zero Mist.kit q4 true q106) :);
       (Mist.Rule.bridge_pn q5 q7 false q103 (@And.left _ _ (@Model.rho_basic _ w X)) q107 :)
     have q110 := Tropic.Step.prod_nz Mist.kit q11 q10 q14 rfl q97 q109
     have q111 := Tropic.Step.of_zero Mist.kit q16 false (Mist.Rule.log_mul _ _ _ rfl q110)
     have q112 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 2407 9)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q53 q111) 32
     have q113 := Mist.Rule.bridge_lr q17 q14 false q95 (Tropic.Step.pos_one Mist.kit)
     have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 11))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q59 q113) 32
     have q115 := Tropic.Lin.plus _ _ _ _ _ q92 _ (Tropic.Lin.plus _ _ _ _ _ q112 _ q114)
     have q117 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q28)) (Tropic.Op.leSub Mist.kit q11 q28) (@And.right _ _ (@And.right _ _ (@Model.rho_sub_rules _ w X P)))
     have q118 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q21 q18)) (Tropic.Op.leSub Mist.kit q21 q18) (And.right (Geo.slack_basic E w))
     have q119 := Mist.Rule.bridge_nn q24 q23 false (Tropic.Op.maxY Mist.kit q7 q23) (@And.left _ _ (@Model.rho_basic _ w _))
     have q123 := fun (q116 : Tropic.Good Mist.kit true true q18) => have q120 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 rfl true false (Mist.Rule.bridge_nn q21 q18 true q118 q116) q119 :);
       have q121 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q120) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q121) :)
     have q124 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 M)) (Tropic.Op.leSub Mist.kit q18 M) (@Budget.slack _ _ _ qi1 _ _ _ _ h)
     have q125 := Tropic.Lin.ofGood _ _ true q9 true _ _ q68 (Mist.Rule.bridge_lr q18 M false q124 q123)
     have q126 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 13))) q125 32
     have q127 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q17)) (Tropic.Op.leSub Mist.kit q7 q17) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w X)))
     have q133 := fun (q129 : ¬Tropic.Good Mist.kit true false q21) => have q130 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 rfl true false (Tropic.Step.sign_cover _ _ q129) q119 :);
       have q131 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q130) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q131) :)
     have q135 := Tropic.spot_intro Mist.kit q43 29 q36 2407 rfl rfl
     have q136 := Tropic.spot_intro Mist.kit q43 24 (Real.log q31) 2407 rfl rfl
     have q137 := Tropic.Lin.rscale _ _ _ _ q136 _ _ q69 _ _ (Mist.Rule.log_pow M 18)
     have q138 := Tropic.Lin.rzPlus _ _ _ q137 _ (@Tropic.Lin.rzNeg _ q43 _ (@Tropic.Lin.radd _ q43 _ _ (@Tropic.spot_intro _ q43 25 _ 2407 rfl rfl) _ _ q136 q32 _ (@Tropic.spot_intro _ q43 26 q32 2407 rfl rfl) rfl))
     have q139 := Tropic.spot_intro Mist.kit q43 27 q35 2407 rfl rfl
     have q140 := Tropic.spot_intro Mist.kit q43 28 q34 2407 rfl rfl
     have q141 := Tropic.spot_intro Mist.kit q43 26 q32 2407 rfl rfl
     have q142 := Tropic.Lin.radd Mist.kit q43 q35 (Tropic.Pack.spot (Nat.pow 2407 27)) q139 q34 (Tropic.Pack.spot (Nat.pow 2407 28)) q140 q32 (Tropic.Pack.spot (Nat.pow 2407 26)) q141 (Tropic.Op.subRow Mist.kit q32 q34)
     have q143 := Tropic.Lin.radd _ _ _ _ q135 _ _ q140 _ _ q58 (Tropic.Op.subRow Mist.kit (Real.log q17) q34)
     have q144 := Tropic.Lin.rzPlus _ _ _ q142 _ (Tropic.Lin.rzNeg _ _ _ q143)
     have q145 := Tropic.spot_intro Mist.kit q43 6 (Real.log q10) 2407 rfl rfl
     have q146 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q43 _ (@Tropic.Lin.rscale _ q43 _ _ (@Tropic.spot_intro _ q43 6 _ 2407 rfl rfl) _ _ q69 1 16 (@Mist.Rule.log_pow M 16))) _ (Tropic.Lin.radd _ _ _ _ q82 _ _ q145 _ _ q55 rfl)
     have q147 := Tropic.Lin.rzPlus _ _ _ q146 _ (@Tropic.Lin.rzPlus _ q43 _ (Tropic.Lin.rzNeg _ _ _ q56) _ q60)
     have q148 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q138 _ q144) _ q147
     have q149 := Tropic.spot_intro Mist.kit q43 31 q40 2407 rfl rfl
     have q150 := Tropic.spot_intro Mist.kit q43 32 q39 2407 rfl rfl
     have q151 := Tropic.spot_intro Mist.kit q43 30 q37 2407 rfl rfl
     have q152 := Tropic.Lin.radd _ _ _ _ q149 _ _ q150 _ _ q151 (Tropic.Op.subRow Mist.kit q37 q39)
     have q153 := Tropic.spot_intro Mist.kit q43 34 q41 2407 rfl rfl
     have q154 := Tropic.spot_intro Mist.kit q43 33 (Tropic.Op.sub Mist.kit q41 q39) 2407 rfl rfl
     have q155 := Tropic.Lin.radd _ _ _ _ q154 _ _ q150 _ _ q153 (Tropic.Op.subRow Mist.kit q41 q39)
     have q156 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q152) _ q155
     have q157 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q43 _ (@Tropic.Lin.rzTimes _ q43 _ q70 2) _ (@Tropic.Lin.radd _ q43 q19 _ q64 _ _ (@Tropic.spot_intro _ q43 25 _ 2407 rfl rfl) q37 _
       (@Tropic.spot_intro _ q43 30 q37 2407 rfl rfl) rfl)) _ q156
     have q158 := Tropic.spot_intro Mist.kit q43 35 q42 2407 rfl rfl
     have q159 := Tropic.Lin.radd Mist.kit q43 q42 (Tropic.Pack.spot (Nat.pow 2407 35)) q158 q41 (Tropic.Pack.spot (Nat.pow 2407 34)) q153 q25 (Tropic.Pack.spot (Nat.pow 2407 19)) q73 (Tropic.Op.subRow Mist.kit q25 q41)
     have q160 := Tropic.Lin.rzPlus Mist.kit q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 16)) (Tropic.Pack.spot (Nat.pow 2407 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 17)))) q66 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 35)) (Tropic.Pack.spot (Nat.pow 2407 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 19)))) q159
     have q161 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q65 _ _ q73 _ _ q76 rfl) _ (@Tropic.Lin.rzPlus _ q43 _ (Tropic.Lin.rzNeg _ _ _ q80) _ q84)
     have q162 := Tropic.Lin.rzPlus _ _ _ q157 _ (Tropic.Lin.rzPlus _ _ _ q160 _ q161)
     have q163 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q148 _ q162)
     have q167 := @Iff.mp (q23 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q17)) (Tropic.Op.leSub Mist.kit q23 q17) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q169 := fun (q166 : ¬Tropic.Good Mist.kit true false q17) => Mist.Rule.bridge_np q23 q17 true q167 q166 (@And.left _ _ (@Model.rho_basic _ w _))
     have q170 := @Iff.mp (1 ≤ q18) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q18)) (Tropic.Op.leSub Mist.kit q17 q18) (And.left (Geo.slack_basic E w))
     have q172 := fun (q165 : ¬Tropic.Good Mist.kit true false q18) => Mist.Rule.bridge_np q17 q18 true q170 q165 (Classical.byContradiction q169)
     have q174 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q38)) (Tropic.Op.leSub Mist.kit q23 q38) (@And.right _ _ (@Geo.delta_compare E w _))
     have q186 := fun (q181 : Tropic.Good Mist.kit false false q31) => have q182 := (@Iff.mp (Tropic.Good Mist.kit false false q31) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q31 17 rfl) q181 :);
       have q183 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q4 31 rfl) q182 :); have q184 := (Iff.mpr q104 (Tropic.Step.of_zero Mist.kit q4 true q183) :);
       (Mist.Rule.bridge_pn q5 q7 false q103 (@And.left _ _ (@Model.rho_basic _ w X)) q184 :)
     have q190 := Tropic.Lin.ofGood _ _ true q36 true _ _ q68 (Mist.Rule.bridge_lr q18 M false q124 q123)
     have q191 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 13))) q190 2
     have q192 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 11))) (Tropic.Lin.ofGood _ _ true q36 true _ _ q59 q113) _ q191
     have q193 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2407 9)) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q53 q111) _ q192
     have q199 := fun (q194 : Tropic.Good Mist.kit false false q18) => have q195 := (Mist.Rule.bridge_nn q21 q18 true q118 (Tropic.Step.of_zero Mist.kit q18 true q194) :);
       have q196 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 rfl true false q195 q119 :); have q197 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q196)
       (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q197) :)
     have q212 := fun (q208 : Tropic.Good Mist.kit true true q21) => have q209 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 (@Eq.refl ℝ q28) true false q208 q119 :); have q210 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false
       (Mist.Rule.bridge_nn q11 q28 true q117 q209) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q210) :)
     have q213 := Tropic.Lin.ofGood _ _ true q36 true _ _ (@Tropic.spot_intro _ q43 16 _ 2407 rfl rfl) (Mist.Rule.bridge_lr q21 q18 false q118 q212)
     have q222 := fun (q218 : Tropic.Good Mist.kit false false q21) => have q219 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 (@Eq.refl ℝ q28) true false (Tropic.Step.of_zero Mist.kit q21 true q218) q119 :);
       have q220 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q219) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q220) :)
     have q227 := fun (q223 : Tropic.Good Mist.kit false false q24) => have q224 := (Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (Classical.byContradiction q133) (Tropic.Step.of_zero Mist.kit q24 true q223) :);
       have q225 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q224) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q225) :)
     have q228 := Tropic.Step.prod_nz Mist.kit q21 q24 q28 rfl q222 q227
     have q229 := Tropic.Step.of_zero Mist.kit q30 false (Mist.Rule.log_mul _ _ _ rfl q228)
     have q233 := fun (q230 : Tropic.Good Mist.kit true true q11) => have q231 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 (@Eq.refl ℝ q14) true false q230 (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q231) :)
     have q234 := Tropic.Lin.ofGood _ _ true q36 true _ _ q83 (Mist.Rule.bridge_lr q11 q28 false q117 q233)
     have q235 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2407 21)) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q78 q229) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 23))) q234
     let q239 : ℝ := Tropic.Op.sub Mist.kit q17 q33
     have q262 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q43 16 _ 2407 rfl rfl) (Mist.Rule.bridge_lr q21 q18 false q118 q212)
     have q263 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 16))) q262 32
     have q268 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 2407 21)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q78 q229) 32
     have q269 := Tropic.Lin.ofGood _ _ true q9 true _ _ q83 (Mist.Rule.bridge_lr q11 q28 false q117 q233)
     have q270 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 23))) q269 32
     have q274 := fun (q1 : ¬1 ≤ q3) => have q241 := (fun (q238 : Tropic.Good Mist.kit true true q239) => have q240 := (@Iff.mpr (1 ≤ q3) (Tropic.Good Mist.kit true true q239) (Tropic.Op.leSub Mist.kit q17 q33) q238 :); (q1 q240 :) :);
       have q254 := (fun (q134 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q24 q7)) => have q175 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q23 q134) :); have q180 := (fun
       (q164 : Tropic.Good Mist.kit false false q2) => have q173 := (Tropic.Step.prod_sign _ _ _ q38 rfl _ _ (Classical.byContradiction q172) (Tropic.Step.of_zero Mist.kit q2 true q164) :);
       have q176 := (Mist.Rule.bridge_nn q24 q23 true q175 (Mist.Rule.bridge_nn q23 q38 true q174 q173) :); have q177 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 (@Eq.refl ℝ q28) false true (Classical.byContradiction q133) q176 :);
       have q178 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q177) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :); (Tropic.Step.pos_one _
       (Mist.Rule.bridge_nn q17 q14 true q95 q178) :) :); have q187 := (Tropic.Step.prod_nz Mist.kit q2 q31 q33 rfl q180 q186 :); have q188 := (Tropic.Step.of_zero Mist.kit q35 true (Mist.Rule.log_mul _ _ _ rfl q187) :);
       have q189 := (Tropic.Lin.plus _ _ _ _ _ q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 27))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q139 q188) :); have q200 := (Tropic.Step.prod_nz Mist.kit q18 q2 q38 rfl q199 q180 :);
       have q201 := (Tropic.Step.of_zero Mist.kit q40 false (Mist.Rule.log_mul _ _ _ rfl q200) :); have q206 := (fun (q202 : Tropic.Good Mist.kit true true q23) => have q203 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28
       (@Eq.refl ℝ q28) false true (Classical.byContradiction q133) (Mist.Rule.bridge_nn q24 q23 true q175 q202) :); have q204 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q203)
       (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q17 q14 true q95 q204) :) :); have q207 := (Tropic.Lin.ofGood _ _ true q36 true _ _ q154 (Mist.Rule.bridge_lr q23 q38 false q174 q206) :);
       have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 33))) q207 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 16))) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 2407 31)) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q149 q201) _ q214 :); have q216 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q23 q134) :); have q217 := (Tropic.Lin.ofGood Mist.kit q43 true q36 true q42
       (Tropic.Pack.spot (Nat.pow 2407 35)) q158 (Tropic.Step.of_zero Mist.kit q42 true q216) :); have q236 := (Tropic.Lin.plus Mist.kit q43 true q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 35))) q217 (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 2407 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 23)))) q235 :); have q237 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q189 _ q193) _ (Tropic.Lin.plus _ _ _ _ _ q215 _ q236) :);
       have q249 := (fun (q243 : ¬Tropic.Good Mist.kit true false q2) => have q244 := (Tropic.Step.prod_sign _ _ q2 q38 rfl _ true (Classical.byContradiction q172) (Tropic.Step.sign_cover _ _ q243) :);
       have q245 := (Mist.Rule.bridge_nn q24 q23 true q175 (Mist.Rule.bridge_nn q23 q38 true q174 q244) :); have q246 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 (@Eq.refl ℝ q28) false true (Classical.byContradiction q133) q245 :);
       have q247 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q246) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :); (Tropic.Step.pos_one _
       (Mist.Rule.bridge_nn q17 q14 true q95 q247) :) :); have q250 := (Tropic.Step.prod_sign Mist.kit q2 q31 q33 (@Eq.refl ℝ q33) false false (Classical.byContradiction q249) (Tropic.Step.pow_even Mist.kit M q31 9 rfl) :);
       have q252 := (fun (q242 : Tropic.Good Mist.kit true true q33) => Tropic.Step.prod_nz Mist.kit q2 q31 q33 rfl q180 q186 (Tropic.Step.sign_zero _ _ q250 q242) :); (Tropic.Lin.finish Mist.kit q43 true q36 true (Tropic.Pack.spot
       (Nat.pow 2407 29)) q135 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 24)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 1)) 18))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 25)) (Tropic.Pack.spot (Nat.pow 2407 24))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 2407 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 27)) (Tropic.Pack.spot (Nat.pow 2407 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 26))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 29)) (Tropic.Pack.spot (Nat.pow 2407 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 1)) 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 2407 7)) (Tropic.Pack.spot (Nat.pow 2407 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 9))
       (Tropic.Pack.spot (Nat.pow 2407 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 11)) (Tropic.Pack.spot (Nat.pow 2407 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 2407 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 13)) (Tropic.Pack.spot (Nat.pow 2407 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 14)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 14)) (Tropic.Pack.spot (Nat.pow 2407 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 30)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 31)) (Tropic.Pack.spot (Nat.pow 2407 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 30))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 33)) (Tropic.Pack.spot (Nat.pow 2407 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 34)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 2407 16)) (Tropic.Pack.spot (Nat.pow 2407 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 35)) (Tropic.Pack.spot
       (Nat.pow 2407 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 17)) (Tropic.Pack.spot (Nat.pow 2407 19))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 2407 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 21)) (Tropic.Pack.spot (Nat.pow 2407 22))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 2407 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 23)) (Tropic.Pack.spot (Nat.pow 2407 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 7))))))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 2407 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 11))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 13))) 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 31)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 16))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 35))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 23))))))) q237 0 (@Tropic.checked _ q43 _ 2407 rfl rfl)
       (Mist.Rule.bridge_s q17 q33 false q241 q252) :) :); have q255 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q254) :); have q259 := (fun (q128 : Tropic.Good Mist.kit true true q7) =>
       have q256 := (Tropic.Step.prod_sign Mist.kit q21 q24 q28 (@Eq.refl ℝ q28) false true (Classical.byContradiction q133) (Mist.Rule.bridge_nn q24 q7 true q255 q128) :);
       have q257 := (Tropic.Step.prod_sign Mist.kit q11 q10 q14 rfl true false (Mist.Rule.bridge_nn q11 q28 true q117 q256) (Tropic.Step.pow_even Mist.kit M q10 8 rfl) :); (Tropic.Step.pos_one _
       (Mist.Rule.bridge_nn q17 q14 true q95 q257) :) :); have q260 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q43 15 _ 2407 rfl rfl) (Mist.Rule.bridge_lr q7 q17 false q127 q259) :);
       have q261 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 15))) q260 15 :); have q264 := (Tropic.Lin.plus _ _ _ _ _ q126 _ (Tropic.Lin.plus _ _ _ _ _ q261 _ q263) :);
       have q265 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q254) :); have q266 := (Tropic.Lin.ofGood Mist.kit q43 true q9 true q26 (Tropic.Pack.spot (Nat.pow 2407 18)) q72 (Tropic.Step.of_zero Mist.kit q26 true q265) :);
       have q267 := (Tropic.Lin.times Mist.kit q43 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 18))) q266 32 :); have q271 := (Tropic.Lin.plus _ _ _ _ _ q267 _ (Tropic.Lin.plus _ _ _ _ _ q268 _ q270) :);
       have q272 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q115) _ (Tropic.Lin.plus _ _ _ _ _ q264 _ q271) :);
       (Tropic.Lin.finish Mist.kit q43 true q9 true (Tropic.Pack.spot (Nat.pow 2407 4)) (@Tropic.spot_intro _ _ 4 _ 2407 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 1)) 32))) 17) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 2)) (Tropic.Pack.spot (Nat.pow 2407 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 3))))) 17) (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 4)) (Tropic.Pack.spot (Nat.pow 2407 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 2))))) 17))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 1)) 16)))) 32) (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 7)) (Tropic.Pack.spot (Nat.pow 2407 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 8)))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 9)) (Tropic.Pack.spot (Nat.pow 2407 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 8))))) 32) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 2407 11)) (Tropic.Pack.spot (Nat.pow 2407 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 12)))) 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 2407 13)) (Tropic.Pack.spot (Nat.pow 2407 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 14)))) 32) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 15))
          (Tropic.Pack.spot (Nat.pow 2407 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 5)))) 15) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 16)) (Tropic.Pack.spot (Nat.pow 2407 14)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 17)))) 32))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 18)) (Tropic.Pack.spot (Nat.pow 2407 5)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 19)))) 32) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 17)) (Tropic.Pack.spot (Nat.pow 2407 19))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 2407 20)))) 32)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 21)) (Tropic.Pack.spot (Nat.pow 2407 22))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 2407 20))))) 32) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2407 23)) (Tropic.Pack.spot (Nat.pow 2407 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 7)))) 32)))))
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 3))) 17)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 12)) 17) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 2407 9)) 32) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 11))) 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 13))) 32)
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 15))) 15) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 16))) 32))) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 18))) 32) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2407 21)) 32) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2407 23))) 32))))) q272 16
          (@Tropic.checked _ q43 _ 2407 rfl rfl) (Mist.Rule.bridge_s q5 q7 false q103 q259) :)
     exact Classical.byContradiction q274)
  have hd X (hx : X ∈ D) : E.rho w X ≤ E.rho w (d • X) * M :=
    rho_nsmul h.slack h.loss h.inv (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := Model.rho E.toModel w X
                                        let q3 := q2 * M ^ 2
                                        let q4 : ℝ := Tropic.Op.pow Mist.kit M 2
                                        let q5 := Real.log q2
                                        let q6 : ℝ := Tropic.Op.add Mist.kit q5 (Real.log q4)
                                        let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q4
                                        let q8 := Real.log q7
                                        let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
                                        let q10 : ℝ := Tropic.Step.one Mist.kit
                                        let q11 : ℝ := Tropic.Op.sub Mist.kit (Real.log M) (Real.log q10)
                                        let q12 : ℝ := Tropic.Op.pow Mist.kit M 32
                                        let q13 : ℝ := Tropic.Op.inv Mist.kit q12
                                        let q14 := Real.log q13
                                        let q15 : (Tropic.Basis Mist.kit) := { base := 207, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) (Tropic.fork Mist.kit 1 (fun h => Real.log M)
                                                                                 fun h => q5)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
                                          (fun h => Tropic.Op.sub Mist.kit (Real.log q10) q8) (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => q11)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q12) fun h =>
                                          q14) (Tropic.fork Mist.kit 11 (fun h => Tropic.Step.zero Mist.kit) fun h => Tropic.Op.sub Mist.kit q14 q5))) }
                                        have q16 := Tropic.spot_intro Mist.kit q15 0 (Real.log q4) 207 rfl rfl
                                        have q17 := Tropic.spot_intro Mist.kit q15 1 (Real.log M) 207 rfl rfl
                                        have q18 := Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ (Mist.Rule.log_pow M 2)
                                        have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 2 q5 207 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro Mist.kit q15 3 q6 207 rfl rfl) rfl
                                        have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                        have q21 := Tropic.Lin.radd Mist.kit q15 q9 (Tropic.Pack.spot (Nat.pow 207 4)) (Tropic.spot_intro Mist.kit q15 4 q9 207 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 207 5))
                                          (Tropic.spot_intro Mist.kit q15 5 q8 207 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 207 3)) (Tropic.spot_intro Mist.kit q15 3 q6 207 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                                        have q22 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 4)) (Tropic.Pack.spot (Nat.pow 207 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 207 3)))) q21
                                        have q23 := Tropic.spot_intro Mist.kit q15 7 (Real.log q10) 207 rfl rfl
                                        have q24 := Tropic.spot_intro Mist.kit q15 6 (Tropic.Op.sub Mist.kit (Real.log q10) q8) 207 rfl rfl
                                        have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q15 5 q8 207 rfl rfl) _ _ q23 (Tropic.Op.subRow Mist.kit (Real.log q10) q8)
                                        have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
                                        have q27 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q10)
                                        have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 8 q11 207 rfl rfl) _ _ q23 _ _ q17 q27
                                        have q29 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 8)) (Tropic.Pack.spot (Nat.pow 207 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 207 1)))) q28
                                        have q30 := Tropic.spot_intro Mist.kit q15 9 (Real.log q12) 207 rfl rfl
                                        have q31 := Tropic.Lin.rscale _ _ _ _ q30 _ _ q17 _ _ (Mist.Rule.log_pow M 32)
                                        have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q29 30) _ q31
                                        have q33 := Tropic.spot_intro Mist.kit q15 10 q14 207 rfl rfl
                                        have q34 := Tropic.spot_intro Mist.kit q15 11 (Tropic.Step.zero Mist.kit) 207 rfl rfl
                                        have q35 := Tropic.Lin.radd Mist.kit q15 q14 (Tropic.Pack.spot (Nat.pow 207 10)) q33 (Real.log q12) (Tropic.Pack.spot (Nat.pow 207 9)) q30 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot
                                          (Nat.pow 207 11)) q34 (Mist.Rule.log_inv q12)
                                        have q36 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 10)) (Tropic.Pack.spot (Nat.pow 207 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 207 11)))) q35
                                        have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q15 12 _ 207 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 2 q5 207 rfl rfl) _ _ q33 (Tropic.Op.subRow Mist.kit q14 q5)
                                        have q38 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzNeg _ _ _ q37)
                                        have q39 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q38)
                                        have q40 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                        let q51 : ℝ := Tropic.Op.sub Mist.kit q13 q2
                                        have q54 := fun (q50 : Tropic.Good Mist.kit true true q51) => have q52 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q51) (Tropic.Op.leSub Mist.kit q13 q2) q50 :);
                                          (Iff.mp (Tropic.Op.ltNot Mist.kit q2 q13) (hr _ hx) q52 :)
                                        have q55 := Tropic.Step.inv_good Mist.kit q12 q13 (@Eq.refl ℝ q13) true true
                                        have q60 := fun (q49 : Tropic.Good Mist.kit false false q4) => have q56 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M)
                                          (Tropic.Step.pow_zero_link Mist.kit M q4 1 rfl) q49 :); have q57 := (@Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false M)
                                          (Tropic.Step.pow_zero_link Mist.kit M q12 31 rfl) q56 :); have q58 := (Iff.mpr q55 (Tropic.Step.of_zero Mist.kit q12 true q57) :);
                                          (Mist.Rule.bridge_pn q13 q2 false q54 (@And.left _ _ (@Model.rho_basic _ w X)) q58 :)
                                        have q66 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
                                        have q67 := Tropic.Lin.times Mist.kit q15 true q11 (Tropic.Pack.spot (Nat.pow 207 7)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q23 q66) 31
                                        have q71 := fun (q68 : ¬Tropic.Good Mist.kit true false q51) => have q69 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q51) (Tropic.Op.leSub Mist.kit q13 q2) (Tropic.Step.sign_cover _ _ q68) :);
                                          (Iff.mp (Tropic.Op.ltNot Mist.kit q2 q13) (hr _ hx) q69 :)
                                        have q77 := Tropic.spot_intro Mist.kit q15 12 (Tropic.Op.sub Mist.kit q14 q5) 207 rfl rfl
                                        have q84 := fun (q81 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q10)) => have q82 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q10))
                                          (Tropic.Op.leSub Mist.kit M q10) q81 :); (@Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q10 M) hm q82 :)
                                        have q85 := Mist.Rule.bridge_s M q10 false q84 (Tropic.Step.pos_one Mist.kit)
                                        have q87 := fun (q1 : ¬q3 < 1) => have q44 := (fun (q42 : ¬Tropic.Op.le Mist.kit q10 q7) => have q43 := (@Iff.mpr (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q7 q10) q42 :); (q1 q43 :) :);
                                          have q45 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q7)) (Tropic.Op.leSub Mist.kit q10 q7) (Classical.byContradiction q44) :); have q48 := (fun
                                          (q41 : Tropic.Good Mist.kit false false q2) => have q46 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q2 true q41)
                                          (Tropic.Step.pow_even Mist.kit M q4 1 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q10 q7 true q45 q46) :) :); have q61 := (Tropic.Step.prod_nz Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) q48 q60 :);
                                          have q62 := (Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q61) :); have q63 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q15 4 q9 207 rfl rfl) q62 :);
                                          have q64 := (Tropic.Lin.plus Mist.kit q15 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 11))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q34 q40) (Tropic.Pack.spot (Nat.pow 207 4)) q63 :);
                                          have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q39) _ q64 :); have q75 := (fun (q72 : Tropic.Good Mist.kit true true q2) =>
                                          have q73 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) true false q72 (Tropic.Step.pow_even Mist.kit M q4 1 rfl) :); (Tropic.Step.pos_one _
                                          (Mist.Rule.bridge_nn q10 q7 true q45 q73) :) :); have q76 := (Mist.Rule.bridge_l q13 q2 false (Classical.byContradiction q71) q75 :); have q78 := (Mist.Rule.bridge_lr q10 q7 false q45
                                          (Tropic.Step.pos_one Mist.kit) :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 6))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q24 q78) (Tropic.Pack.spot
                                          (Nat.pow 207 12)) (Tropic.Lin.ofGood _ _ true q11 false _ _ q77 q76) :); have q80 := (Tropic.Lin.plus Mist.kit q15 true q11 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 7)) 31) q67
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 6))) (Tropic.Pack.spot (Nat.pow 207 12))) q79 :);
                                          (Tropic.Lin.finish Mist.kit q15 true q11 true (Tropic.Pack.spot (Nat.pow 207 8)) (@Tropic.spot_intro _ _ 8 _ 207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 1)) 2))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 2)) (Tropic.Pack.spot (Nat.pow 207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 3))))) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 4)) (Tropic.Pack.spot (Nat.pow 207 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 3)))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 6)) (Tropic.Pack.spot (Nat.pow 207 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 7)))))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 8)) (Tropic.Pack.spot (Nat.pow 207 7))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 207 1))))) 30) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 1)) 32))))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 10)) (Tropic.Pack.spot (Nat.pow 207 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 207 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 12)) (Tropic.Pack.spot (Nat.pow 207 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 207 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 11))) (Tropic.Pack.spot (Nat.pow 207 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 207 7)) 31) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 6))) (Tropic.Pack.spot (Nat.pow 207 12))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q80) 29
                                             (@Tropic.checked _ q15 _ 207 rfl rfl) q85 :)
                                        exact Classical.byContradiction q87))
  have hl X (hx : X ∈ D) (hne : X ≠ 0) : 1 ≤ w.v ((pole E j).eval X) :=
    pole_large hne (by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        let q2 := Model.rho E.toModel w X
                        let q3 := Geo.slack E w
                        let q4 := q2 * q3 ^ 32
                        let q5 : ℝ := Tropic.Op.pow Mist.kit q3 32
                        let q6 := Real.log q2
                        let q7 : ℝ := Tropic.Op.add Mist.kit q6 (Real.log q5)
                        let q8 : ℝ := Tropic.Op.mul Mist.kit q2 q5
                        let q9 := Real.log q8
                        let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
                        let q11 : ℝ := Tropic.Step.one Mist.kit
                        let q12 : ℝ := Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 32)
                        let q13 := Real.log q12
                        let q14 : ℝ := Tropic.Op.sub Mist.kit q13 q6
                        let q15 : (Tropic.Basis Mist.kit) := { base := 215, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => q6))
                                                                 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q7) fun h => q10) (Tropic.fork Mist.kit 5 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q11) q9)))
                                                                 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q11) (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Op.pow Mist.kit M 32)) fun h => Real.log M))
                          (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q13) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 12 (fun h => q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log M)))) }
                        have q16 := Tropic.spot_intro Mist.kit q15 0 (Real.log q5) 215 rfl rfl
                        have q17 := Tropic.spot_intro Mist.kit q15 1 (Real.log q3) 215 rfl rfl
                        have q18 := Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ (Mist.Rule.log_pow q3 32)
                        have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 2 q6 215 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro Mist.kit q15 3 q7 215 rfl rfl) rfl
                        have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                        have q21 := Tropic.Lin.radd Mist.kit q15 q10 (Tropic.Pack.spot (Nat.pow 215 4)) (Tropic.spot_intro Mist.kit q15 4 q10 215 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 215 5))
                          (Tropic.spot_intro Mist.kit q15 5 q9 215 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 215 3)) (Tropic.spot_intro Mist.kit q15 3 q7 215 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
                        have q22 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 4)) (Tropic.Pack.spot (Nat.pow 215 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 3)))) q21
                        have q23 := Tropic.spot_intro Mist.kit q15 7 (Real.log q11) 215 rfl rfl
                        have q24 := Tropic.spot_intro Mist.kit q15 6 (Tropic.Op.sub Mist.kit (Real.log q11) q9) 215 rfl rfl
                        have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q15 5 q9 215 rfl rfl) _ _ q23 (Tropic.Op.subRow Mist.kit (Real.log q11) q9)
                        have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
                        have q27 := Tropic.spot_intro Mist.kit q15 8 (Real.log (Tropic.Op.pow Mist.kit M 32)) 215 rfl rfl
                        have q28 := Tropic.spot_intro Mist.kit q15 9 (Real.log M) 215 rfl rfl
                        have q29 := Tropic.Lin.rscale Mist.kit q15 (Real.log (Tropic.Op.pow Mist.kit M 32)) (Tropic.Pack.spot (Nat.pow 215 8)) q27 (Real.log M) (Tropic.Pack.spot (Nat.pow 215 9)) q28 1 32 (Mist.Rule.log_pow M 32)
                        have q30 := Tropic.spot_intro Mist.kit q15 10 q13 215 rfl rfl
                        have q31 := Tropic.spot_intro Mist.kit q15 11 (Tropic.Step.zero Mist.kit) 215 rfl rfl
                        have q32 := Tropic.Lin.radd _ _ _ _ q30 _ _ q27 _ _ q31 (Mist.Rule.log_inv (Tropic.Op.pow Mist.kit M 32))
                        have q33 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q32)
                        have q34 := Tropic.spot_intro Mist.kit q15 12 q14 215 rfl rfl
                        have q35 := Tropic.Lin.radd Mist.kit q15 q14 (Tropic.Pack.spot (Nat.pow 215 12)) q34 q6 (Tropic.Pack.spot (Nat.pow 215 2)) (Tropic.spot_intro Mist.kit q15 2 q6 215 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 215 10)) q30
                          (Tropic.Op.subRow Mist.kit q13 q6)
                        have q36 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 12)) (Tropic.Pack.spot (Nat.pow 215 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 10)))) q35
                        have q37 := Tropic.spot_intro Mist.kit q15 13 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log M)) 215 rfl rfl
                        have q38 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log M)
                        have q39 := Tropic.Lin.rzTimes Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 13)) (Tropic.Pack.spot (Nat.pow 215 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 1))))
                          (Tropic.Lin.radd _ _ _ _ q37 _ _ q28 _ _ q17 q38) 32
                        have q40 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q39)
                        have q41 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q40)
                        have q42 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                        have q43 := Tropic.Lin.ofGood Mist.kit q15 true q14 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 215 11)) q31 q42
                        have q60 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                        have q64 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (@And.left _ _ (@And.right _ _ (Model.rho_basic E.toModel w X)))
                        have q66 := fun (q63 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q2 q11 true q64 q63 (And.left (Model.rho_basic E.toModel w X))
                        have q67 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q3)) (Tropic.Op.leSub Mist.kit q11 q3) (And.left (Geo.slack_basic E w))
                        have q69 := fun (q62 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q11 q3 true q67 q62 (Classical.byContradiction q66)
                        have q75 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 M)) (Tropic.Op.leSub Mist.kit q3 M) (@Budget.slack _ _ _ qi1 _ _ _ _ h)
                        let q83 : ℝ := Tropic.Op.sub Mist.kit q12 q2
                        have q86 := fun (q82 : Tropic.Good Mist.kit true true q83) => have q84 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q83) (Tropic.Op.leSub Mist.kit q12 q2) q82 :);
                          (Iff.mp (Tropic.Op.ltNot Mist.kit q2 q12) (hr _ hx) q84 :)
                        have q92 := fun (q1 : ¬q4 < 1) => have q47 := (fun (q45 : ¬Tropic.Op.le Mist.kit q11 q8) => have q46 := (@Iff.mpr (q4 < 1) _ (Tropic.Op.ltNot Mist.kit q8 q11) q45 :); (q1 q46 :) :); have q48 := (@Iff.mp _
                          (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q8)) (Tropic.Op.leSub Mist.kit q11 q8) (Classical.byContradiction q47) :); have q51 := (fun (q44 : Tropic.Good Mist.kit false false q2) =>
                          have q49 := (Tropic.Step.prod_sign Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) true false (Tropic.Step.of_zero Mist.kit q2 true q44) (Tropic.Step.pow_even Mist.kit q3 q5 16 rfl) :); (Tropic.Step.pos_one _
                          (Mist.Rule.bridge_nn q11 q8 true q48 q49) :) :); have q55 := (fun (q52 : Tropic.Good Mist.kit false false q5) => have q53 := (Tropic.Step.prod_sign Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) false true (And.left
                          (Model.rho_basic E.toModel w X)) (Tropic.Step.of_zero Mist.kit q5 true q52) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q8 true q48 q53) :) :);
                          have q56 := (Tropic.Step.prod_nz Mist.kit q2 q5 q8 rfl q51 q55 :); have q57 := (Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q56) :); have q58 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                          (Tropic.spot_intro Mist.kit q15 4 q10 215 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus Mist.kit q15 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 11))) q43 (Tropic.Pack.spot (Nat.pow 215 4)) q58 :);
                          have q74 := (fun (q61 : Tropic.Good Mist.kit true true q3) => have q70 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q69) q61 :); have q71 := (@Iff.mpr (Tropic.Good Mist.kit false false q5)
                          (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 31 rfl) q70 :); have q72 := (Tropic.Step.prod_sign Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) false true (And.left
                          (Model.rho_basic E.toModel w X)) (Tropic.Step.of_zero Mist.kit q5 true q71) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q8 true q48 q72) :) :); have q76 := (Tropic.Lin.ofGood Mist.kit q15 true q14 true
                          (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log M)) (Tropic.Pack.spot (Nat.pow 215 13)) q37 (Mist.Rule.bridge_lr q3 M false q75 q74) :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 215 13))) q76 32 :); have q78 := (Mist.Rule.bridge_lr q11 q8 false q48 (Tropic.Step.pos_one Mist.kit) :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 6)))
                          (Tropic.Lin.ofGood _ _ true q14 true _ _ q24 q78) _ q77 :); have q80 := (Tropic.Lin.plus Mist.kit q15 true q14 (Tropic.Pack.spot (Nat.pow 215 7)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q23 q60) (Tropic.Pack.plus
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 13))) 32)) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.plus _ _ _ _ _ q41 _ q59) _ q80 :); have q90 := (fun (q87 : Tropic.Good Mist.kit true true q2) => have q88 := (Tropic.Step.prod_sign Mist.kit q2 q5 q8 (@Eq.refl ℝ q8) true false q87
                          (Tropic.Step.pow_even Mist.kit q3 q5 16 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q8 true q48 q88) :) :);
                          (Tropic.Lin.finish Mist.kit q15 true q14 true (Tropic.Pack.spot (Nat.pow 215 12)) (@Tropic.spot_intro _ _ 12 _ 215 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 215 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 215 1)) 32)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 215 2)) (Tropic.Pack.spot (Nat.pow 215 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 215 4)) (Tropic.Pack.spot (Nat.pow 215 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 6))
                             (Tropic.Pack.spot (Nat.pow 215 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 215 8)) 1)
                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 215 9)) 32))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 10)) (Tropic.Pack.spot (Nat.pow 215 8)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 12)) (Tropic.Pack.spot (Nat.pow 215 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 13)) (Tropic.Pack.spot (Nat.pow 215 9))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 215 1)))) 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 11))) (Tropic.Pack.spot (Nat.pow 215 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 215 7))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 215 13))) 32)))) q81 0 (@Tropic.checked _ q15 _ 215 rfl rfl)
                             (Mist.Rule.bridge_s q12 q2 false q86 q90) :)
                        exact Classical.byContradiction q92)) j
  have hj X hx hne : (pole E j).Jump X 0 :=
    jump_zero_iff.mpr (w.v.pos_iff.mp (one_pos.trans_le (hl X hx hne)))
  apply D.holds_of_shell
  · intro X hx
    rcases eq_or_ne X 0 with rfl|hne
    · exact ((L.zero ne).div (jump_pole E j)).reg (by omega)
    have ne' : X ≠ P := by rintro rfl; have := far X hx; norm_num at this
    exact (L.reg ne' (by (set_option backward.isDefEq.respectTransparency false in
                          let q3 := Model.rho E.toModel w X
                          let q4 := Tropic.Op.mul Mist.kit (Model.rho E.toModel w (d • X)) M
                          have q5 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) (hd _ hx)
                          have q6 := And.right (And.right (Model.rho_basic E.toModel w (d • X)))
                          have q12 := fun (q8 : ¬Tropic.Good Mist.kit true false M) => have q9 := (Tropic.Step.prod_sign Mist.kit (Model.rho E.toModel w (d • X)) M q4 rfl false true (@And.left _ _ (Model.rho_basic E.toModel w (d • X)))
                            (Tropic.Step.sign_cover _ _ q8) :); have q10 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q3 q4 true q5 q9) :); have q11 := (Iff.mp (@And.right _ _
                            (@And.right _ _ (@Model.rho_basic _ w X))) q10 :); (Iff.mp (Iff.refl (¬X = 0)) hne q11 :)
                          have q16 := fun (q2 : d • X = 0) => have q7 := (Tropic.Step.of_zero Mist.kit (Model.rho E.toModel w (d • X)) true (Iff.mpr q6 q2) :); have q13 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q7
                            (Classical.byContradiction q12) :); have q14 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q3 q4 true q5 q13) :); have q15 := (Iff.mp (@And.right _ _
                            (@And.right _ _ (@Model.rho_basic _ w X))) q14 :); (Iff.mp (Iff.refl (¬X = 0)) hne q15 :)
                          have q17 := fun (q1 : ¬d • X ≠ 0) => q1 (Iff.mpr (Iff.refl (¬d • X = 0)) q16)
                          exact Classical.byContradiction q17))).over (hj X hx hne)
  have hD : (M ^ 33)⁻¹ < D.r := by simp only [D,Disk.recenter_r,Budget.r]; (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 : ℝ := Tropic.Op.pow Mist.kit M 33
                                                                            let q3 : ℝ := Tropic.Op.inv Mist.kit q2
                                                                            let q4 := Real.log q3
                                                                            let q5 : ℝ := Tropic.Op.pow Mist.kit M 32
                                                                            let q6 : ℝ := Tropic.Op.inv Mist.kit q5
                                                                            let q7 : ℝ := Tropic.Step.one Mist.kit
                                                                            let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log M) (Real.log q7)
                                                                            let q9 : (Tropic.Basis Mist.kit) := { base := 83, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h =>
                                                                                                                    Real.log M) (Tropic.fork Mist.kit 2 (fun h => q4) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5
                                                                              (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q6) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) q4)
                                                                              (Tropic.fork Mist.kit 7 (fun h => q8) fun h => Real.log q7))) }
                                                                            have q10 := Tropic.spot_intro Mist.kit q9 0 (Real.log q2) 83 rfl rfl
                                                                            have q11 := Tropic.spot_intro Mist.kit q9 3 (Tropic.Step.zero Mist.kit) 83 rfl rfl
                                                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 2 q4 83 rfl rfl) _ _ q10 _ _ q11 (Mist.Rule.log_inv q2)
                                                                            have q13 := Tropic.spot_intro Mist.kit q9 4 (Real.log q5) 83 rfl rfl
                                                                            have q14 := Tropic.spot_intro Mist.kit q9 1 (Real.log M) 83 rfl rfl
                                                                            have q15 := Tropic.Lin.rscale Mist.kit q9 (Real.log q5) (Tropic.Pack.spot (Nat.pow 83 4)) q13 (Real.log M) (Tropic.Pack.spot (Nat.pow 83 1)) q14 1 32
                                                                              (Mist.Rule.log_pow M 32)
                                                                            have q16 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 83 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                              (Tropic.Pack.spot (Nat.pow 83 1)) 32))) q15
                                                                            have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q16
                                                                            have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 83 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 83 rfl rfl) 1 33
                                                                              (@Mist.Rule.log_pow M 33)) _ q17
                                                                            have q19 := Tropic.spot_intro Mist.kit q9 5 (Real.log q6) 83 rfl rfl
                                                                            have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q13 _ _ q11 (Mist.Rule.log_inv q5)
                                                                            have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 6 _ 83 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 2 q4 83 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit
                                                                              (Real.log q6) q4)
                                                                            have q22 := Tropic.spot_intro Mist.kit q9 8 (Real.log q7) 83 rfl rfl
                                                                            have q23 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q7)
                                                                            have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 7 q8 83 rfl rfl) _ _ q22 _ _ q14 q23
                                                                            have q25 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 83 7)) (Tropic.Pack.spot (Nat.pow 83 8))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 83 1)))) q24
                                                                            have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q25)
                                                                            have q27 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q26)
                                                                            let q34 : ℝ := Tropic.Op.sub Mist.kit M q7
                                                                            have q37 := fun (q33 : ¬Tropic.Good Mist.kit true false q34) => have q35 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q34) (Tropic.Op.leSub Mist.kit M q7)
                                                                              (Tropic.Step.sign_cover _ _ q33) :); (@Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q7 M) hm q35 :)
                                                                            have q38 := Tropic.Step.inv_good Mist.kit q2 q3 (@Eq.refl ℝ q3) true true
                                                                            have q39 := Tropic.Step.inv_good Mist.kit q2 q3 (@Eq.refl ℝ q3) false false
                                                                            have q40 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) false false
                                                                            have q41 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true false
                                                                            have q42 := Iff.mpr q41 (Tropic.Step.pow_even Mist.kit M q5 16 rfl)
                                                                            have q48 := fun (q32 : Tropic.Good Mist.kit true true q6) => have q43 := (@Iff.mp (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false M)
                                                                              (Tropic.Step.pow_zero_link Mist.kit M q5 31 rfl) (Iff.mp q40 (Tropic.Step.sign_zero _ _ q42 q32)) :); have q44 := (@Iff.mpr (Tropic.Good Mist.kit false false q2)
                                                                              (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q2 32 rfl) q43 :); have q45 := (Tropic.Step.of_zero Mist.kit q3 true
                                                                              (Iff.mpr q39 q44) :); have q46 := (Iff.mp (Tropic.Step.pow_odd Mist.kit M q2 16 rfl true) (Iff.mp q38 q45) :);
                                                                              (Mist.Rule.bridge_np M q7 false (Classical.byContradiction q37) (Tropic.Step.pos_one Mist.kit) q46 :)
                                                                            have q49 := Tropic.spot_intro Mist.kit q9 6 (Tropic.Op.sub Mist.kit (Real.log q6) q4) 83 rfl rfl
                                                                            have q51 := Tropic.Step.of_zero Mist.kit (Real.log q7) false Real.log_one
                                                                            have q52 := Tropic.Lin.ofGood Mist.kit q9 true q8 false (Real.log q7) (Tropic.Pack.spot (Nat.pow 83 8)) q22 q51
                                                                            have q56 := fun (q54 : Tropic.Good Mist.kit true true q34) => @Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q7 M) hm (@Iff.mpr _ _
                                                                              (Tropic.Op.leSub Mist.kit M q7) q54)
                                                                            have q57 := Mist.Rule.bridge_s M q7 false q56 (Tropic.Step.pos_one Mist.kit)
                                                                            have q59 := fun (q1 : (¬(M ^ 33)⁻¹ < (M ^ 32)⁻¹ :)) => have q30 := (fun (q28 : ¬Tropic.Op.le Mist.kit q6 q3) => q1 (Iff.mpr
                                                                              (Tropic.Op.ltNot Mist.kit q3 q6) q28) :); have q31 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3)
                                                                              (Classical.byContradiction q30) :); have q50 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q49 (Mist.Rule.bridge_lr q6 q3 false q31 q48) :);
                                                                              have q53 := (Tropic.Lin.plus Mist.kit q9 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 83 6))) q50 (Tropic.Pack.spot (Nat.pow 83 8)) q52 :);
                                                                              (Tropic.Lin.finish Mist.kit q9 true q8 true (Tropic.Pack.spot (Nat.pow 83 7)) (@Tropic.spot_intro _ _ 7 _ 83 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 83 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                 (Nat.pow 83 1)) 33))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 83 2)) (Tropic.Pack.spot
                                                                                 (Nat.pow 83 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 83 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                 (Nat.pow 83 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 83 1)) 32)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.spot (Nat.pow 83 5)) (Tropic.Pack.spot (Nat.pow 83 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 83 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 83 6)) (Tropic.Pack.spot (Nat.pow 83 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 83 5)))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 83 7)) (Tropic.Pack.spot (Nat.pow 83 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 83 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 83 6))) (Tropic.Pack.spot (Nat.pow 83 8))))
                                                                                 (Tropic.Lin.plus _ _ _ _ _ q27 _ q53) 0 (@Tropic.checked _ q9 _ 83 rfl rfl) q57 :)
                                                                            exact Classical.byContradiction q59)
  filter_upwards [D.near, D.far hD, D.avoid 0, L.formula.filter_mono D.generic]
    with X hx hx' hne hf
  have hx'' : (M ^ 33)⁻¹ < E.rho w X := by simpa [D] using hx'
  rw [eval_div hf.1.reg (hj X hx hne), map_div₀, hf.2]
  have hb : (E.delta w (H.b + d • X) / E.delta w (d • X)) ^ j ≤ (M ^ j) ^ 36 := by
    apply raise (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 := E.delta w (H.b + d • X)
                     let q3 := E.delta w (d • X)
                     let q5 := Geo.slack E w
                     have q6 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q5
                     have q7 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q5)) q6 (And.left (Geo.slack_basic E w))
                     have q9 := fun (q4 : Tropic.Good Mist.kit false false q5) => have q8 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q5 true q7 (Tropic.Step.of_zero Mist.kit q5 true q4) :); (Tropic.Step.pos_one _ q8 :)
                     have q11 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl false false
                     let q15 := Tropic.Op.mul Mist.kit q5 q3
                     have q17 := fun (q14 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.bridge_np (Model.rho E.toModel w (d • X)) q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q15) (@And.right _ _ (@Geo.delta_compare E w _))) q14
                       (@And.left _ _ (@Model.rho_basic _ w _))
                     let q20 := Model.rho E.toModel w X
                     have q21 := Tropic.Op.leSub Mist.kit q20 (Tropic.Step.one Mist.kit)
                     have q22 := @Iff.mp (q20 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 (Tropic.Step.one Mist.kit))) q21 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w X)))
                     have q24 := fun (q19 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q20 (Tropic.Step.one Mist.kit) true q22 q19 (@And.left _ _ (@Model.rho_basic _ w X))
                     have q26 := fun (q18 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q5 true q7 q18 (Classical.byContradiction q24)
                     let q33 := Tropic.Op.mul Mist.kit q5 q2
                     have q35 := fun (q32 : ¬Tropic.Good Mist.kit true false q33) => Mist.Rule.bridge_np (Model.rho E.toModel w (H.b + d • X)) q33 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q33) (@And.right _ _ (@Geo.delta_compare E w _))) q32
                       (@And.left _ _ (@Model.rho_basic _ w _))
                     have q40 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true false
                     have q46 := fun (q1 : ¬0 ≤ q2 / q3) => have q13 := (fun (q10 : Tropic.Good Mist.kit false false q3) => have q12 := (Tropic.Step.prod_right _ q2 _ (Tropic.Op.div Mist.kit q2 q3) (Tropic.Op.divRow Mist.kit q2 q3)
                       (Iff.mpr q11 q10) :); (q1 (Tropic.Step.of_zero _ _ false q12) :) :); have q31 := (fun (q29 : Tropic.Good Mist.kit false false q2) => have q30 := (Tropic.Step.prod_left Mist.kit q2 (Tropic.Op.inv Mist.kit q3)
                       (Tropic.Op.div Mist.kit q2 q3) (Tropic.Op.divRow Mist.kit q2 q3) q29 :); (q1 (Tropic.Step.of_zero _ _ false q30) :) :); have q39 := (fun (q28 : ¬Tropic.Good Mist.kit true false q2) =>
                       have q36 := (Tropic.Step.prod_sign _ _ q2 q33 rfl _ true (Classical.byContradiction q26) (Tropic.Step.sign_cover _ _ q28) :); have q37 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q35) q36 :);
                       (Tropic.Step.prod_nz Mist.kit q5 q2 q33 (@Eq.refl ℝ q33) q9 q31 q37 :) :); have q42 := (fun (q27 : Tropic.Good Mist.kit true false q3) => have q41 := (Tropic.Step.prod_sign _ _ _ (Tropic.Op.div Mist.kit q2 q3)
                       (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Classical.byContradiction q39) (Iff.mpr q40 q27) :); (q1 q41 :) :); have q43 := (Tropic.Step.prod_sign _ _ q3 q15 rfl _ true (Classical.byContradiction q26)
                       (Tropic.Step.sign_cover _ _ q42) :); have q44 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q17) q43 :); (Tropic.Step.prod_nz Mist.kit q5 q3 q15 (@Eq.refl ℝ q15) q9 q13 q44 :)
                     exact Classical.byContradiction q46))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := H.b + d • X
     let q3 := E.delta w q2
     let q4 := E.delta w (d • X)
     let q5 : ℝ := Tropic.Op.inv Mist.kit q4
     let q6 := Real.log q3
     let q7 : ℝ := Tropic.Op.add Mist.kit q6 (Real.log q5)
     let q8 : ℝ := Tropic.Op.div Mist.kit q3 q4
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
     let q11 : ℝ := Tropic.Op.pow Mist.kit M 36
     let q12 : ℝ := Tropic.Op.sub Mist.kit q9 (Real.log q11)
     let q13 := Model.rho E.toModel w (d • X)
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.mul Mist.kit q13 M
     let q16 := Real.log q15
     let q17 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 (Real.log M)) q16
     let q18 := Model.rho E.toModel w X
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.pow Mist.kit M 33
     let q21 : ℝ := Tropic.Op.inv Mist.kit q20
     let q22 : ℝ := Tropic.Op.sub Mist.kit q19 (Real.log q21)
     let q23 := Geo.slack E w
     let q24 := Real.log q23
     let q25 := Model.rho E.toModel w q2
     let q26 := Real.log q25
     let q27 : ℝ := Tropic.Op.add Mist.kit q24 q26
     let q28 : ℝ := Tropic.Op.mul Mist.kit q23 q25
     let q29 := Real.log q28
     let q30 : ℝ := Tropic.Op.sub Mist.kit q27 q29
     let q31 : ℝ := Tropic.Op.add Mist.kit q24 (Real.log q4)
     let q32 : ℝ := Tropic.Op.mul Mist.kit q23 q4
     let q33 := Real.log q32
     let q34 : ℝ := Tropic.Op.sub Mist.kit q31 q33
     let q35 : ℝ := Tropic.Step.one Mist.kit
     let q36 : (Tropic.Basis Mist.kit) := { base := 139, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4)
                                              (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) fun h => q6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q10) (Tropic.fork Mist.kit 6 (fun h => q9)
                                              fun h => Real.log q11))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log M) fun h => q12) (Tropic.fork Mist.kit 10 (fun h => q14) fun h =>
                                              Tropic.Op.add Mist.kit q14 (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q17) fun h => q16) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit q19 q16)
                                              fun h => q19)))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Real.log q20) fun h => Real.log q21) (Tropic.fork Mist.kit 18
       (fun h => q22) fun h => Tropic.Op.sub Mist.kit q24 (Real.log M))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => q24) fun h => q26) (Tropic.fork Mist.kit 22 (fun h => q27) fun h => q30))) (Tropic.fork Mist.kit 27
       (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q29) fun h => Tropic.Op.sub Mist.kit q6 q29) (Tropic.fork Mist.kit 26 (fun h => q31) fun h => q34)) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => q33) fun h =>
       Tropic.Op.sub Mist.kit q14 q33) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit q26 (Real.log q35)) fun h => Real.log q35)))) }
     have q37 := Tropic.spot_intro Mist.kit q36 0 (Real.log q5) 139 rfl rfl
     have q38 := Tropic.spot_intro Mist.kit q36 1 (Real.log q4) 139 rfl rfl
     have q39 := Tropic.spot_intro Mist.kit q36 2 (Tropic.Step.zero Mist.kit) 139 rfl rfl
     have q40 := Tropic.Lin.radd _ _ _ _ q37 _ _ q38 _ _ q39 (Mist.Rule.log_inv q4)
     have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 3 q6 139 rfl rfl) _ _ q37 _ _ (Tropic.spot_intro Mist.kit q36 4 q7 139 rfl rfl) rfl
     have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ q41
     have q43 := Tropic.spot_intro Mist.kit q36 7 (Real.log q11) 139 rfl rfl
     have q44 := Tropic.spot_intro Mist.kit q36 8 (Real.log M) 139 rfl rfl
     have q45 := Tropic.Lin.rscale Mist.kit q36 (Real.log q11) (Tropic.Pack.spot (Nat.pow 139 7)) q43 (Real.log M) (Tropic.Pack.spot (Nat.pow 139 8)) q44 1 36 (Mist.Rule.log_pow M 36)
     have q46 := Tropic.Lin.radd Mist.kit q36 q10 (Tropic.Pack.spot (Nat.pow 139 5)) (Tropic.spot_intro Mist.kit q36 5 q10 139 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 139 6)) (Tropic.spot_intro Mist.kit q36 6 q9 139 rfl rfl) q7
       (Tropic.Pack.spot (Nat.pow 139 4)) (Tropic.spot_intro Mist.kit q36 4 q7 139 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
     have q47 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 5)) (Tropic.Pack.spot (Nat.pow 139 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 4)))) q46
     have q48 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q45)
     have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 9 q12 139 rfl rfl) _ _ q43 _ _ (Tropic.spot_intro Mist.kit q36 6 q9 139 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q11))
     have q50 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 9)) (Tropic.Pack.spot (Nat.pow 139 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 6)))) q49
     have q51 := Tropic.spot_intro Mist.kit q36 10 q14 139 rfl rfl
     have q52 := Tropic.Lin.radd _ _ _ _ q51 _ _ q44 _ _ (@Tropic.spot_intro _ q36 11 _ 139 rfl rfl) rfl
     have q53 := Tropic.spot_intro Mist.kit q36 13 q16 139 rfl rfl
     have q54 := Tropic.spot_intro Mist.kit q36 15 q19 139 rfl rfl
     have q55 := Tropic.spot_intro Mist.kit q36 14 (Tropic.Op.sub Mist.kit q19 q16) 139 rfl rfl
     have q56 := Tropic.Lin.radd _ _ _ _ q55 _ _ q53 _ _ q54 (Tropic.Op.subRow Mist.kit q19 q16)
     have q57 := Tropic.spot_intro Mist.kit q36 16 (Real.log q20) 139 rfl rfl
     have q58 := Tropic.Lin.rscale _ _ _ _ q57 _ _ q44 _ _ (Mist.Rule.log_pow M 33)
     have q59 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzNeg _ _ _ q58)
     have q60 := Tropic.spot_intro Mist.kit q36 12 q17 139 rfl rfl
     have q61 := Tropic.spot_intro Mist.kit q36 11 (Tropic.Op.add Mist.kit q14 (Real.log M)) 139 rfl rfl
     have q62 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q14 (Real.log M)) q16
     have q63 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q60 _ _ q53 _ _ q61 q62)
     have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q52) _ (Tropic.Lin.rzPlus _ _ _ q63 _ q59)
     have q65 := Tropic.spot_intro Mist.kit q36 17 (Real.log q21) 139 rfl rfl
     have q66 := Tropic.Lin.radd _ _ _ _ q65 _ _ q57 _ _ q39 (Mist.Rule.log_inv q20)
     have q67 := Tropic.spot_intro Mist.kit q36 18 q22 139 rfl rfl
     have q68 := Tropic.Lin.radd _ _ _ _ q67 _ _ q65 _ _ q54 (Tropic.Op.subRow Mist.kit q19 (Real.log q21))
     have q69 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 18)) (Tropic.Pack.spot (Nat.pow 139 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 15)))) q68
     have q70 := Tropic.spot_intro Mist.kit q36 20 q24 139 rfl rfl
     have q71 := Tropic.spot_intro Mist.kit q36 21 q26 139 rfl rfl
     have q72 := Tropic.spot_intro Mist.kit q36 22 q27 139 rfl rfl
     have q73 := Tropic.Lin.radd _ _ _ _ q70 _ _ q71 _ _ q72 (@Eq.refl ℝ q27)
     have q74 := Tropic.spot_intro Mist.kit q36 23 q30 139 rfl rfl
     have q75 := Tropic.spot_intro Mist.kit q36 24 q29 139 rfl rfl
     have q76 := Tropic.Lin.radd _ _ _ _ q74 _ _ q75 _ _ q72 (Tropic.Op.subRow Mist.kit q27 q29)
     have q77 := Tropic.Lin.rzPlus _ _ _ q73 _ (Tropic.Lin.rzNeg _ _ _ q76)
     have q78 := Tropic.spot_intro Mist.kit q36 19 (Tropic.Op.sub Mist.kit q24 (Real.log M)) 139 rfl rfl
     have q79 := Tropic.Lin.radd _ _ _ _ q78 _ _ q44 _ _ q70 (Tropic.Op.subRow Mist.kit q24 (Real.log M))
     have q80 := Tropic.Lin.rzTimes Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 19)) (Tropic.Pack.spot (Nat.pow 139 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 20)))) q79 2
     have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q66 _ q69) _ (Tropic.Lin.rzPlus _ _ _ q80 _ q77)
     have q82 := Tropic.spot_intro Mist.kit q36 27 q34 139 rfl rfl
     have q83 := Tropic.spot_intro Mist.kit q36 28 q33 139 rfl rfl
     have q84 := Tropic.spot_intro Mist.kit q36 26 q31 139 rfl rfl
     have q85 := Tropic.Lin.radd Mist.kit q36 q34 (Tropic.Pack.spot (Nat.pow 139 27)) q82 q33 (Tropic.Pack.spot (Nat.pow 139 28)) q83 q31 (Tropic.Pack.spot (Nat.pow 139 26)) q84 (Tropic.Op.subRow Mist.kit q31 q33)
     have q86 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 27)) (Tropic.Pack.spot (Nat.pow 139 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 26)))) q85
     have q87 := Tropic.spot_intro Mist.kit q36 29 (Tropic.Op.sub Mist.kit q14 q33) 139 rfl rfl
     have q88 := Tropic.Lin.radd _ _ _ _ q87 _ _ q83 _ _ q51 (Tropic.Op.subRow Mist.kit q14 q33)
     have q89 := Tropic.spot_intro Mist.kit q36 31 (Real.log q35) 139 rfl rfl
     have q90 := Tropic.spot_intro Mist.kit q36 30 (Tropic.Op.sub Mist.kit q26 (Real.log q35)) 139 rfl rfl
     have q91 := Tropic.Lin.radd _ _ _ _ q90 _ _ q89 _ _ q71 (Tropic.Op.subRow Mist.kit q26 (Real.log q35))
     have q92 := Tropic.Lin.rzPlus _ _ _ q86 _ (Tropic.Lin.rzPlus _ _ _ q88 _ q91)
     have q93 := Tropic.spot_intro Mist.kit q36 25 (Tropic.Op.sub Mist.kit q6 q29) 139 rfl rfl
     have q94 := Tropic.Lin.radd _ _ _ _ q93 _ _ q75 _ _ (Tropic.spot_intro Mist.kit q36 3 q6 139 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q29)
     have q95 := Tropic.Lin.rzPlus _ _ _ q94 _ (Tropic.Lin.radd _ _ _ _ q70 _ _ q38 _ _ q84 rfl)
     have q96 := Tropic.Lin.rzPlus _ _ _ q81 _ (Tropic.Lin.rzPlus _ _ _ q95 _ q92)
     have q97 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q48 _ q64) _ q96
     let q100 : ℝ := Tropic.Op.sub Mist.kit q8 q11
     let q105 := Model.rho E.toModel w H.b
     have q106 := @Iff.mp (q105 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q105 q35)) (Tropic.Op.leSub Mist.kit q105 q35) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q108 := fun (q104 : ¬Tropic.Good Mist.kit true false q35) => Mist.Rule.bridge_np q105 q35 true q106 q104 (@And.left _ _ (@Model.rho_basic _ w _))
     have q109 := @Iff.mp (1 ≤ q23) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q35 q23)) (Tropic.Op.leSub Mist.kit q35 q23) (And.left (Geo.slack_basic E w))
     have q111 := fun (q103 : ¬Tropic.Good Mist.kit true false q23) => Mist.Rule.bridge_np q35 q23 true q109 q103 (Classical.byContradiction q108)
     let q112 : ℝ := Tropic.Op.mul Mist.kit q23 q3
     have q113 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q112)) (Tropic.Op.leSub Mist.kit q25 q112) (And.right (Geo.delta_compare E w q2))
     have q117 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q28)) (Tropic.Op.leSub Mist.kit q3 q28) (@And.left _ _ (Geo.delta_compare E w q2))
     let q120 : ℝ := Tropic.Op.sub Mist.kit q18 q21
     have q123 := fun (q119 : Tropic.Good Mist.kit true true q120) => have q121 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q120) (Tropic.Op.leSub Mist.kit q18 q21) q119 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q21 q18) hx'' q121 :)
     have q124 := Tropic.Step.inv_good Mist.kit q20 q21 (@Eq.refl ℝ q21) true false
     have q126 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 M)) (Tropic.Op.leSub Mist.kit q23 M) (@Budget.slack _ _ _ qi1 _ _ _ _ h)
     have q128 := fun (q125 : ¬Tropic.Good Mist.kit true false M) => Mist.Rule.bridge_np q23 M true q126 q125 (Classical.byContradiction q111)
     have q129 := Iff.mpr (Tropic.Step.pow_odd Mist.kit M q20 16 rfl false) (Classical.byContradiction q128)
     have q130 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q15)) (Tropic.Op.leSub Mist.kit q18 q15) (hd _ hx)
     have q131 := Tropic.Step.inv_good Mist.kit q4 q5 rfl true true
     have q133 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q32)) (Tropic.Op.leSub Mist.kit q13 q32) (@And.right _ _ (@Geo.delta_compare E w _))
     have q136 := fun (q118 : ¬Tropic.Good Mist.kit true false q5) => have q132 := (Tropic.Step.prod_sign _ _ _ q32 (@Eq.refl ℝ q32) _ _ (Classical.byContradiction q111) (Iff.mp q131 (Tropic.Step.sign_cover _ _ q118)) :);
       have q134 := (Tropic.Step.prod_sign Mist.kit q13 M q15 (@Eq.refl ℝ q15) true false (Mist.Rule.bridge_nn q13 q32 true q133 q132) (Classical.byContradiction q128) :);
       (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q15 true q130 q134) :)
     have q145 := fun (q140 : Tropic.Good Mist.kit false false q5) => have q141 := (Iff.mp q131 (Tropic.Step.of_zero Mist.kit q5 true q140) :); have q142 := (Tropic.Step.prod_sign _ _ _ q32 (@Eq.refl ℝ q32) _ _
       (Classical.byContradiction q111) q141 :); have q143 := (Tropic.Step.prod_sign Mist.kit q13 M q15 (@Eq.refl ℝ q15) true false (Mist.Rule.bridge_nn q13 q32 true q133 q142) (Classical.byContradiction q128) :);
       (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q15 true q130 q143) :)
     let q150 : ℝ := Tropic.Op.mul Mist.kit q23 q13
     have q151 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q150)) (Tropic.Op.leSub Mist.kit q4 q150) (And.left (Geo.delta_compare E w (d • X)))
     have q157 := fun (q149 : Tropic.Good Mist.kit false false q13) => have q152 := (Tropic.Step.prod_right Mist.kit q23 q13 q150 rfl q149 :); have q153 := (Mist.Rule.bridge_nn q4 q150 true q151
       (Tropic.Step.of_zero Mist.kit q150 true q152) :); have q154 := (Tropic.Step.prod_sign Mist.kit q23 q4 q32 (@Eq.refl ℝ q32) false true (Classical.byContradiction q111) q153 :); have q155 := (Tropic.Step.prod_sign Mist.kit q13 M q15
       (@Eq.refl ℝ q15) true false (Mist.Rule.bridge_nn q13 q32 true q133 q154) (Classical.byContradiction q128) :); (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q15 true q130 q155) :)
     have q159 := @Iff.mp (q18 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q35)) (Tropic.Op.leSub Mist.kit q18 q35) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w X)))
     have q160 := Tropic.Step.inv_good Mist.kit q20 q21 (@Eq.refl ℝ q21) true true
     have q161 := Tropic.Step.inv_good Mist.kit q20 q21 (@Eq.refl ℝ q21) false false
     have q167 := fun (q158 : Tropic.Good Mist.kit false false M) => have q162 := (@Iff.mpr (Tropic.Good Mist.kit false false q20) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q20 32 rfl) q158 :);
       have q163 := (Tropic.Step.of_zero Mist.kit q21 true (Iff.mpr q161 q162) :); have q164 := (Iff.mp (Tropic.Step.pow_odd Mist.kit M q20 16 rfl true) (Iff.mp q160 q163) :); have q165 := (Mist.Rule.bridge_nn q35 q23 true q109
       (Mist.Rule.bridge_nn q23 M true q126 q164) :); (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q35 true q159 q165) :)
     have q168 := Tropic.Step.prod_nz Mist.kit q13 M q15 rfl q157 q167
     have q169 := Tropic.Step.of_zero Mist.kit q17 false (Mist.Rule.log_mul _ _ _ rfl q168)
     have q170 := Tropic.Lin.ofGood Mist.kit q36 true q12 false q17 (Tropic.Pack.spot (Nat.pow 139 12)) q60 q169
     have q178 := fun (q174 : Tropic.Good Mist.kit true true q21) => have q175 := (Mist.Rule.bridge_nn q23 M true q126 (@Iff.mp _ _ (Tropic.Step.pow_odd Mist.kit M q20 16 rfl true) (@Iff.mp _ _ q160 q174)) :);
       have q176 := (Mist.Rule.bridge_nn q18 q35 true q159 (Mist.Rule.bridge_nn q35 q23 true q109 q175) :); (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) q176 :)
     have q180 := fun (q173 : ¬Tropic.Good Mist.kit true false q22) => Mist.Rule.bridge_s _ _ false q123 q178 (Tropic.Step.sign_cover _ _ q173)
     have q181 := Tropic.Lin.ofGood Mist.kit q36 true q12 false q22 (Tropic.Pack.spot (Nat.pow 139 18)) q67 (Classical.byContradiction q180)
     have q185 := fun (q182 : Tropic.Good Mist.kit true true q23) => have q183 := (Mist.Rule.bridge_nn q18 q35 true q159 (Mist.Rule.bridge_nn q35 q23 true q109 q182) :); (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) q183 :)
     have q186 := Tropic.Lin.ofGood Mist.kit q36 true q12 true (Tropic.Op.sub Mist.kit q24 (Real.log M)) (Tropic.Pack.spot (Nat.pow 139 19)) q78 (Mist.Rule.bridge_lr q23 M false q126 q185)
     have q187 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 19))) q186 2
     have q188 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 139 18)) q181 _ q187
     have q189 := Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129)
     have q190 := Tropic.Lin.ofGood _ _ true q12 true _ _ q55 (Mist.Rule.bridge_lr q18 q15 false q130 q189)
     have q191 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 14))) q190 _ q188
     have q195 := fun (q192 : Tropic.Good Mist.kit false false q23) => have q193 := (Mist.Rule.bridge_nn q35 q23 true q109 (Tropic.Step.of_zero Mist.kit q23 true q192) :);
       (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q35 true q159 q193) :)
     have q210 := Tropic.Step.inv_good Mist.kit q4 q5 rfl false false
     have q215 := fun (q209 : Tropic.Good Mist.kit false false q4) => have q211 := (Tropic.Step.of_zero Mist.kit q5 true (Iff.mpr q210 q209) :); have q212 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ _ (Classical.byContradiction q111)
       (Iff.mp q131 q211) :); have q213 := (Tropic.Step.prod_sign Mist.kit q13 M q15 (@Eq.refl ℝ q15) true false (Mist.Rule.bridge_nn q13 q32 true q133 q212) (Classical.byContradiction q128) :);
       (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q15 true q130 q213) :)
     have q216 := Tropic.Step.prod_nz Mist.kit q23 q4 q32 rfl q195 q215
     have q217 := Tropic.Step.of_zero Mist.kit q34 false (Mist.Rule.log_mul _ _ _ rfl q216)
     have q223 := fun (q220 : Tropic.Good Mist.kit true true q13) => have q221 := (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ q220 (Classical.byContradiction q128) :);
       (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q15 true q130 q221) :)
     have q224 := Tropic.Lin.ofGood _ _ true q12 true _ _ q87 (Mist.Rule.bridge_lr q13 q32 false q133 q223)
     have q225 := Tropic.Step.of_zero Mist.kit (Real.log q35) true Real.log_one
     have q226 := @Iff.mp (q25 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q35)) (Tropic.Op.leSub Mist.kit q25 q35) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w q2)))
     have q244 := fun (q236 : Tropic.Good Mist.kit true true q11) => have q237 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit M q11 18 rfl) q236 :); have q238 := (@Iff.mp (Tropic.Good Mist.kit false false q11)
       (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q11 35 rfl) q237 :); have q239 := (@Iff.mpr (Tropic.Good Mist.kit false false q20) (Tropic.Good Mist.kit false false M)
       (Tropic.Step.pow_zero_link Mist.kit M q20 32 rfl) q238 :); have q240 := (Tropic.Step.of_zero Mist.kit q21 true (Iff.mpr q161 q239) :); have q241 := (Iff.mp (Tropic.Step.pow_odd Mist.kit M q20 16 rfl true) (Iff.mp q160 q240) :);
       have q242 := (Mist.Rule.bridge_nn q35 q23 true q109 (Mist.Rule.bridge_nn q23 M true q126 q241) :); (Mist.Rule.bridge_pn q18 q21 false q123 (Iff.mpr q124 q129) (Mist.Rule.bridge_nn q18 q35 true q159 q242) :)
     have q246 := fun (q1 : (¬q3 / q4 ≤ M ^ 36 :)) => have q102 := (fun (q99 : Tropic.Good Mist.kit true true q100) => have q101 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q100) (Tropic.Op.leSub Mist.kit q8 q11) q99 :); (q1 q101 :) :);
       have q139 := (fun (q98 : Tropic.Good Mist.kit false false q3) => have q114 := (Tropic.Step.prod_right Mist.kit q23 q3 q112 rfl q98 :); have q115 := (Mist.Rule.bridge_nn q25 q112 true q113
       (Tropic.Step.of_zero Mist.kit q112 true q114) :); have q116 := (Tropic.Step.prod_sign Mist.kit q23 q25 q28 (@Eq.refl ℝ q28) false true (Classical.byContradiction q111) q115 :); have q137 := (Tropic.Step.prod_sign Mist.kit q3 q5 q8
       (Tropic.Op.divRow Mist.kit q3 q4) true false (Mist.Rule.bridge_nn q3 q28 true q117 q116) (Classical.byContradiction q136) :); (Mist.Rule.bridge_pn q8 q11 false q102 (Tropic.Step.pow_even Mist.kit M q11 18 rfl) q137 :) :);
       have q146 := (Tropic.Step.prod_nz Mist.kit q3 q5 q8 (Tropic.Op.divRow Mist.kit q3 q4) q139 q145 :); have q147 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q4) q146 :); have q148 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
       (Tropic.spot_intro Mist.kit q36 5 q10 139 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 false q147) :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 139 5)) q148 (Tropic.Pack.spot (Nat.pow 139 12)) q170 :);
       have q172 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q97) _ q171 :); have q200 := (fun (q196 : Tropic.Good Mist.kit false false q25) => have q197 := (Tropic.Step.prod_sign _ _ _ q28 rfl _ _
       (Classical.byContradiction q111) (Tropic.Step.of_zero Mist.kit q25 true q196) :); have q198 := (Tropic.Step.prod_sign Mist.kit q3 q5 q8 (Tropic.Op.divRow Mist.kit q3 q4) true false (Mist.Rule.bridge_nn q3 q28 true q117 q197)
       (Classical.byContradiction q136) :); (Mist.Rule.bridge_pn q8 q11 false q102 (Tropic.Step.pow_even Mist.kit M q11 18 rfl) q198 :) :); have q201 := (Tropic.Step.prod_nz Mist.kit q23 q25 q28 rfl q195 q200 :);
       have q202 := (Tropic.Step.of_zero Mist.kit q30 false (Mist.Rule.log_mul _ _ _ rfl q201) :); have q203 := (Tropic.Lin.ofGood Mist.kit q36 true q12 false q30 (Tropic.Pack.spot (Nat.pow 139 23)) q74 q202 :); have q207 := (fun
       (q204 : Tropic.Good Mist.kit true true q3) => have q205 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q3 q4) _ _ q204 (Classical.byContradiction q136) :); (Mist.Rule.bridge_pn q8 q11 false q102
       (Tropic.Step.pow_even Mist.kit M q11 18 rfl) q205 :) :); have q208 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q93 (Mist.Rule.bridge_lr q3 q28 false q117 q207) :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 139 25))) q208 (Tropic.Pack.spot (Nat.pow 139 27)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q82 q217) :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 139 23)) q203 _ q218 :);
       have q231 := (fun (q227 : Tropic.Good Mist.kit true true q25) => have q228 := (Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (Classical.byContradiction q111) q227 :); have q229 := (Tropic.Step.prod_sign Mist.kit q3 q5 q8
       (Tropic.Op.divRow Mist.kit q3 q4) true false (Mist.Rule.bridge_nn q3 q28 true q117 q228) (Classical.byContradiction q136) :); (Mist.Rule.bridge_pn q8 q11 false q102 (Tropic.Step.pow_even Mist.kit M q11 18 rfl) q229 :) :);
       have q232 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q90 (Mist.Rule.bridge_lr q25 q35 false q226 q231) :); have q233 := (Tropic.Lin.plus Mist.kit q36 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 31)))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q89 q225) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 30))) q232 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 29))) q224 _ q233 :);
       have q235 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q172 _ q191) _ (Tropic.Lin.plus _ _ _ _ _ q219 _ q234) :);
       (Tropic.Lin.finish Mist.kit q36 true q12 true (Tropic.Pack.spot (Nat.pow 139 9)) (@Tropic.spot_intro _ _ 9 _ 139 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 0)) (Tropic.Pack.spot (Nat.pow 139 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 3)) (Tropic.Pack.spot (Nat.pow 139 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 139 5)) (Tropic.Pack.spot (Nat.pow 139 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 139 7)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 139 8)) 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 9)) (Tropic.Pack.spot (Nat.pow 139 7)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 10)) (Tropic.Pack.spot (Nat.pow 139 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 11)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 12)) (Tropic.Pack.spot (Nat.pow 139 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 11))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 14)) (Tropic.Pack.spot (Nat.pow 139 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 139 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 139 8)) 33)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 139 17)) (Tropic.Pack.spot (Nat.pow 139 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 18)) (Tropic.Pack.spot
          (Nat.pow 139 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 15)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 19)) (Tropic.Pack.spot (Nat.pow 139 8)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 20)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 20)) (Tropic.Pack.spot (Nat.pow 139 21))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 139 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 23)) (Tropic.Pack.spot (Nat.pow 139 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 22)))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 25)) (Tropic.Pack.spot (Nat.pow 139 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 139 20)) (Tropic.Pack.spot (Nat.pow 139 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 139 27)) (Tropic.Pack.spot (Nat.pow 139 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 29)) (Tropic.Pack.spot
          (Nat.pow 139 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 30)) (Tropic.Pack.spot (Nat.pow 139 31))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 139 21))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 5)) (Tropic.Pack.spot (Nat.pow 139 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 14))) (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 139 18)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 19))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 139 23)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 139 25))) (Tropic.Pack.spot (Nat.pow 139 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 29))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 139 31))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 139 30))))))) q235 0 (@Tropic.checked _ q36 _ 139 rfl rfl) (Mist.Rule.bridge_s q8 q11 false q102 q244) :)
     exact Classical.byContradiction q246)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := (E.delta w (H.b + d • X) / E.delta w (d • X)) ^ j
   let q3 := X - P - α H
   let q4 := E.delta w q3
   let q5 := E.delta w (X - P)
   let q6 := DFunLike.coe (World.v w) (eval (pole E j) X)
   let q7 := M ^ j
   let q8 := Real.log q2
   let q9 : ℝ := Tropic.Op.add Mist.kit (Real.log L.c) q8
   let q10 : ℝ := Tropic.Op.mul Mist.kit L.c q2
   let q11 := Real.log q10
   let q12 : ℝ := Tropic.Op.sub Mist.kit q9 q11
   let q13 : ℝ := Tropic.Op.inv Mist.kit q5
   let q14 := Real.log q4
   let q15 : ℝ := Tropic.Op.add Mist.kit q14 (Real.log q13)
   let q16 : ℝ := Tropic.Op.div Mist.kit q4 q5
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.sub Mist.kit q15 q17
   let q19 : ℝ := Tropic.Op.add Mist.kit q11 q17
   let q20 : ℝ := Tropic.Op.mul Mist.kit q10 q16
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
   let q23 : ℝ := Tropic.Op.inv Mist.kit q6
   let q24 := Real.log q6
   let q25 : ℝ := Tropic.Op.add Mist.kit q21 (Real.log q23)
   let q26 : ℝ := Tropic.Op.div Mist.kit q20 q6
   let q27 := Real.log q26
   let q28 : ℝ := Tropic.Op.sub Mist.kit q25 q27
   let q29 : ℝ := Tropic.Op.pow Mist.kit q7 56
   let q30 : ℝ := Tropic.Op.add Mist.kit (Real.log L.c) (Real.log q29)
   let q31 : ℝ := Tropic.Op.mul Mist.kit L.c q29
   let q32 := Real.log q31
   let q33 : ℝ := Tropic.Op.sub Mist.kit q30 q32
   let q34 : ℝ := Tropic.Op.sub Mist.kit q27 q32
   let q35 : ℝ := Tropic.Op.pow Mist.kit q7 36
   let q36 := Real.log q35
   let q37 := Geo.slack E w
   let q38 := Real.log q37
   let q39 : ℝ := Tropic.Op.pow Mist.kit M 18
   let q40 : ℝ := Tropic.Op.add Mist.kit (Real.log q5) (Real.log q39)
   let q41 : ℝ := Tropic.Op.mul Mist.kit q5 q39
   let q42 := Real.log q41
   let q43 : ℝ := Tropic.Op.sub Mist.kit q40 q42
   let q44 : ℝ := Tropic.Step.one Mist.kit
   let q45 := Model.rho E.toModel w q3
   let q46 := Real.log q45
   let q47 : ℝ := Tropic.Op.add Mist.kit q38 q46
   let q48 : ℝ := Tropic.Op.mul Mist.kit q37 q45
   let q49 := Real.log q48
   let q50 : ℝ := Tropic.Op.sub Mist.kit q47 q49
   let q51 : ℝ := Tropic.Op.mul Mist.kit q37 q4
   let q52 := Real.log q51
   let q53 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q38 q14) q52
   let q54 : (Tropic.Basis Mist.kit) := { base := 589, env := Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log L.c) (Tropic.fork Mist.kit 1 (fun h =>
                                            q8) fun h => q9)) (Tropic.fork Mist.kit 3 (fun h => q12) (Tropic.fork Mist.kit 4 (fun h => q11) fun h => Real.log q13))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q5)
                                            (Tropic.fork Mist.kit 7 (fun h => Tropic.Step.zero Mist.kit) fun h => q14)) (Tropic.fork Mist.kit 9 (fun h => q15) (Tropic.fork Mist.kit 10 (fun h => q18) fun h => q17)))) (Tropic.fork Mist.kit 17
                                            (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => q19) (Tropic.fork Mist.kit 13 (fun h => q22) fun h => q21)) (Tropic.fork Mist.kit 15 (fun h => Real.log q23) (Tropic.fork Mist.kit 16
                                            (fun h => q24) fun h => q25))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => q28) (Tropic.fork Mist.kit 19 (fun h => q27) fun h => Real.log q29)) (Tropic.fork Mist.kit 21 (fun h =>
                                            Real.log q7) (Tropic.fork Mist.kit 22 (fun h => q30) fun h => q33))))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (fun h => q32)
     (Tropic.fork Mist.kit 25 (fun h => q34) fun h => q36)) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit q8 q36) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit q38 (Real.log M)) fun h => Real.log M)))
     (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 30 (fun h => q38) (Tropic.fork Mist.kit 31 (fun h => Real.log q39) fun h => q40)) (Tropic.fork Mist.kit 33 (fun h => q43) (Tropic.fork Mist.kit 34 (fun h => q42) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q44) q42)))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 36 (fun h => Real.log q44) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.sub Mist.kit (Real.log q44) q24) fun h =>
     Tropic.Op.sub Mist.kit (Real.log M) (Real.log q7))) (Tropic.fork Mist.kit 39 (fun h => q46) (Tropic.fork Mist.kit 40 (fun h => q47) fun h => q50))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => q49)
     (Tropic.fork Mist.kit 43 (fun h => Tropic.Op.sub Mist.kit q14 q49) fun h => Tropic.Op.add Mist.kit q38 q14)) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => q53) fun h => q52) (Tropic.fork Mist.kit 47 (fun h =>
     Tropic.Op.sub Mist.kit q46 q52) fun h => Tropic.Op.sub Mist.kit q46 (Real.log q44)))))) }
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 3 q12 589 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 4 q11 589 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 2 q9 589 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q11)
   have q56 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) 2
   have q57 := Tropic.spot_intro Mist.kit q54 5 (Real.log q13) 589 rfl rfl
   have q58 := Tropic.spot_intro Mist.kit q54 6 (Real.log q5) 589 rfl rfl
   have q59 := Tropic.spot_intro Mist.kit q54 7 (Tropic.Step.zero Mist.kit) 589 rfl rfl
   have q60 := Tropic.Lin.radd Mist.kit q54 (Real.log q13) (Tropic.Pack.spot (Nat.pow 589 5)) q57 (Real.log q5) (Tropic.Pack.spot (Nat.pow 589 6)) q58 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 589 7)) q59 (Mist.Rule.log_inv q5)
   have q61 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 5)) (Tropic.Pack.spot (Nat.pow 589 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 7)))) q60
   have q62 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzTimes _ _ _ q61 2)
   have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 589 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 589 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 589 rfl rfl) rfl) 2) _ q62
   have q64 := Tropic.spot_intro Mist.kit q54 10 q18 589 rfl rfl
   have q65 := Tropic.spot_intro Mist.kit q54 11 q17 589 rfl rfl
   have q66 := Tropic.Lin.radd Mist.kit q54 q18 (Tropic.Pack.spot (Nat.pow 589 10)) q64 q17 (Tropic.Pack.spot (Nat.pow 589 11)) q65 q15 (Tropic.Pack.spot (Nat.pow 589 9)) (Tropic.spot_intro Mist.kit q54 9 q15 589 rfl rfl)
     (Tropic.Op.subRow Mist.kit q15 q17)
   have q67 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 10)) (Tropic.Pack.spot (Nat.pow 589 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 9)))) q66
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q54 _ (@Tropic.Lin.radd _ q54 q14 _ (@Tropic.spot_intro _ q54 8 q14 589 rfl rfl) _ _ q57 q15 _ (@Tropic.spot_intro _ q54 9 q15 589 rfl rfl) rfl) 2) _
     (Tropic.Lin.rzTimes _ _ _ q67 2)
   have q69 := Tropic.spot_intro Mist.kit q54 13 q22 589 rfl rfl
   have q70 := Tropic.spot_intro Mist.kit q54 14 q21 589 rfl rfl
   have q71 := Tropic.spot_intro Mist.kit q54 12 q19 589 rfl rfl
   have q72 := Tropic.Lin.radd Mist.kit q54 q22 (Tropic.Pack.spot (Nat.pow 589 13)) q69 q21 (Tropic.Pack.spot (Nat.pow 589 14)) q70 q19 (Tropic.Pack.spot (Nat.pow 589 12)) q71 (Tropic.Op.subRow Mist.kit q19 q21)
   have q73 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 13)) (Tropic.Pack.spot (Nat.pow 589 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 12)))) q72
   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q54 _ (@Tropic.Lin.radd _ q54 q11 _ (Tropic.spot_intro Mist.kit q54 4 q11 589 rfl rfl) q17 _ q65 q19 _ (@Tropic.spot_intro _ q54 12 q19 589 rfl rfl) rfl) 2) _
     (Tropic.Lin.rzTimes _ _ _ q73 2)
   have q75 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q74)
   have q76 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 _ _ (@Tropic.spot_intro _ q54 15 _ 589 rfl rfl) q24 _ (@Tropic.spot_intro _ q54 16 q24 589 rfl rfl) _ _ q59 (@Mist.Rule.log_inv q6))) 2
   have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzTimes _ q54 _ (@Tropic.Lin.radd _ q54 q21 _ q70 _ _ (@Tropic.spot_intro _ q54 15 _ 589 rfl rfl) q25 _ (@Tropic.spot_intro _ q54 17 q25 589 rfl rfl) rfl) 2)
   have q78 := Tropic.spot_intro Mist.kit q54 18 q28 589 rfl rfl
   have q79 := Tropic.spot_intro Mist.kit q54 19 q27 589 rfl rfl
   have q80 := Tropic.spot_intro Mist.kit q54 17 q25 589 rfl rfl
   have q81 := Tropic.Lin.radd Mist.kit q54 q28 (Tropic.Pack.spot (Nat.pow 589 18)) q78 q27 (Tropic.Pack.spot (Nat.pow 589 19)) q79 q25 (Tropic.Pack.spot (Nat.pow 589 17)) q80 (Tropic.Op.subRow Mist.kit q25 q27)
   have q82 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 18)) (Tropic.Pack.spot (Nat.pow 589 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 17)))) q81
   have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q82 2) _ (@Tropic.Lin.rzTimes _ q54 _ (@Tropic.Lin.rscale _ q54 _ _ (@Tropic.spot_intro _ q54 20 _ 589 rfl rfl) _ _ (@Tropic.spot_intro _ q54 21 _ 589 rfl rfl) 1 56
     (@Mist.Rule.log_pow q7 56)) 2)
   have q84 := Tropic.spot_intro Mist.kit q54 0 (Real.log L.c) 589 rfl rfl
   have q85 := Tropic.spot_intro Mist.kit q54 20 (Real.log q29) 589 rfl rfl
   have q86 := Tropic.spot_intro Mist.kit q54 22 q30 589 rfl rfl
   have q87 := Tropic.Lin.radd _ _ _ _ q84 _ _ q85 _ _ q86 (@Eq.refl ℝ q30)
   have q88 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 0)) (Tropic.Pack.spot (Nat.pow 589 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 22)))) q87
   have q89 := Tropic.spot_intro Mist.kit q54 23 q33 589 rfl rfl
   have q90 := Tropic.spot_intro Mist.kit q54 24 q32 589 rfl rfl
   have q91 := Tropic.Lin.radd Mist.kit q54 q33 (Tropic.Pack.spot (Nat.pow 589 23)) q89 q32 (Tropic.Pack.spot (Nat.pow 589 24)) q90 q30 (Tropic.Pack.spot (Nat.pow 589 22)) q86 (Tropic.Op.subRow Mist.kit q30 q32)
   have q92 := Tropic.Lin.rzTimes Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 23)) (Tropic.Pack.spot (Nat.pow 589 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 22)))) q91 2
   have q93 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q88 2) _ q92
   have q94 := Tropic.spot_intro Mist.kit q54 25 q34 589 rfl rfl
   have q95 := Tropic.Lin.radd _ _ _ _ q94 _ _ q90 _ _ q79 (Tropic.Op.subRow Mist.kit q27 q32)
   have q96 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 25)) (Tropic.Pack.spot (Nat.pow 589 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 19)))) q95
   have q97 := Tropic.spot_intro Mist.kit q54 26 q36 589 rfl rfl
   have q98 := Tropic.spot_intro Mist.kit q54 21 (Real.log q7) 589 rfl rfl
   have q99 := Tropic.Lin.rscale Mist.kit q54 q36 (Tropic.Pack.spot (Nat.pow 589 26)) q97 (Real.log q7) (Tropic.Pack.spot (Nat.pow 589 21)) q98 1 36 (Mist.Rule.log_pow q7 36)
   have q100 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 21)) 36))) q99
   have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q96 2) _ (Tropic.Lin.rzTimes _ _ _ q100 2)
   have q102 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q77 _ q83) _ (Tropic.Lin.rzPlus _ _ _ q93 _ q101)
   have q103 := Tropic.spot_intro Mist.kit q54 31 (Real.log q39) 589 rfl rfl
   have q104 := Tropic.spot_intro Mist.kit q54 29 (Real.log M) 589 rfl rfl
   have q105 := Tropic.Lin.rscale Mist.kit q54 (Real.log q39) (Tropic.Pack.spot (Nat.pow 589 31)) q103 (Real.log M) (Tropic.Pack.spot (Nat.pow 589 29)) q104 1 18 (Mist.Rule.log_pow M 18)
   have q106 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 29)) 18))) q105
   have q107 := Tropic.spot_intro Mist.kit q54 28 (Tropic.Op.sub Mist.kit q38 (Real.log M)) 589 rfl rfl
   have q108 := Tropic.spot_intro Mist.kit q54 30 q38 589 rfl rfl
   have q109 := Tropic.Lin.radd _ _ _ _ q107 _ _ q104 _ _ q108 (Tropic.Op.subRow Mist.kit q38 (Real.log M))
   have q110 := Tropic.Lin.rzTimes Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 28)) (Tropic.Pack.spot (Nat.pow 589 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 30)))) q109 4
   have q111 := Tropic.Lin.rzPlus _ _ _ q110 _ (Tropic.Lin.rzTimes _ _ _ q106 2)
   have q112 := Tropic.spot_intro Mist.kit q54 27 (Tropic.Op.sub Mist.kit q8 q36) 589 rfl rfl
   have q113 := Tropic.Lin.radd _ _ _ _ q112 _ _ q97 _ _ (Tropic.spot_intro Mist.kit q54 1 q8 589 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q36)
   have q114 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q113 2) _ q111
   have q115 := Tropic.spot_intro Mist.kit q54 33 q43 589 rfl rfl
   have q116 := Tropic.spot_intro Mist.kit q54 34 q42 589 rfl rfl
   have q117 := Tropic.spot_intro Mist.kit q54 32 q40 589 rfl rfl
   have q118 := Tropic.Lin.radd Mist.kit q54 q43 (Tropic.Pack.spot (Nat.pow 589 33)) q115 q42 (Tropic.Pack.spot (Nat.pow 589 34)) q116 q40 (Tropic.Pack.spot (Nat.pow 589 32)) q117 (Tropic.Op.subRow Mist.kit q40 q42)
   have q119 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 33)) (Tropic.Pack.spot (Nat.pow 589 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 32)))) q118
   have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q54 _ (@Tropic.Lin.radd _ q54 _ _ q58 _ _ q103 q40 _ (@Tropic.spot_intro _ q54 32 q40 589 rfl rfl) rfl) 2) _ (Tropic.Lin.rzTimes _ _ _ q119 2)
   have q121 := Tropic.spot_intro Mist.kit q54 36 (Real.log q44) 589 rfl rfl
   have q122 := Tropic.spot_intro Mist.kit q54 35 (Tropic.Op.sub Mist.kit (Real.log q44) q42) 589 rfl rfl
   have q123 := Tropic.Lin.radd _ _ _ _ q122 _ _ q116 _ _ q121 (Tropic.Op.subRow Mist.kit (Real.log q44) q42)
   have q124 := Tropic.spot_intro Mist.kit q54 16 q24 589 rfl rfl
   have q125 := Tropic.spot_intro Mist.kit q54 37 (Tropic.Op.sub Mist.kit (Real.log q44) q24) 589 rfl rfl
   have q126 := Tropic.Lin.radd _ _ _ _ q125 _ _ q124 _ _ q121 (Tropic.Op.subRow Mist.kit (Real.log q44) q24)
   have q127 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q123 2) _ (Tropic.Lin.rzTimes _ _ _ q126 2)
   have q128 := Tropic.Lin.rzPlus _ _ _ q114 _ (Tropic.Lin.rzPlus _ _ _ q120 _ q127)
   have q129 := Tropic.spot_intro Mist.kit q54 38 (Tropic.Op.sub Mist.kit (Real.log M) (Real.log q7)) 589 rfl rfl
   have q130 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q7)
   have q131 := Tropic.Lin.radd _ _ _ _ q129 _ _ q98 _ _ q104 q130
   have q132 := Tropic.Lin.rzTimes Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 38)) (Tropic.Pack.spot (Nat.pow 589 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 29)))) q131 40
   have q133 := Tropic.spot_intro Mist.kit q54 39 q46 589 rfl rfl
   have q134 := Tropic.spot_intro Mist.kit q54 40 q47 589 rfl rfl
   have q135 := Tropic.Lin.radd _ _ _ _ q108 _ _ q133 _ _ q134 (@Eq.refl ℝ q47)
   have q136 := Tropic.Lin.rzTimes Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 30)) (Tropic.Pack.spot (Nat.pow 589 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 40)))) q135 3
   have q137 := Tropic.spot_intro Mist.kit q54 41 q50 589 rfl rfl
   have q138 := Tropic.spot_intro Mist.kit q54 42 q49 589 rfl rfl
   have q139 := Tropic.Lin.radd _ _ _ _ q137 _ _ q138 _ _ q134 (Tropic.Op.subRow Mist.kit q47 q49)
   have q140 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q139) 3
   have q141 := Tropic.spot_intro Mist.kit q54 43 (Tropic.Op.sub Mist.kit q14 q49) 589 rfl rfl
   have q142 := Tropic.Lin.radd _ _ _ _ q141 _ _ q138 _ _ (Tropic.spot_intro Mist.kit q54 8 q14 589 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q49)
   have q143 := Tropic.Lin.rzPlus _ _ _ q140 _ (Tropic.Lin.rzTimes _ _ _ q142 3)
   have q144 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q132 _ q136) _ q143
   have q145 := Tropic.Lin.radd _ _ _ _ q108 _ _ (Tropic.spot_intro Mist.kit q54 8 q14 589 rfl rfl) _ _ (@Tropic.spot_intro _ q54 44 _ 589 rfl rfl) rfl
   have q146 := Tropic.spot_intro Mist.kit q54 45 q53 589 rfl rfl
   have q147 := Tropic.spot_intro Mist.kit q54 46 q52 589 rfl rfl
   have q148 := Tropic.spot_intro Mist.kit q54 44 (Tropic.Op.add Mist.kit q38 q14) 589 rfl rfl
   have q149 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q38 q14) q52
   have q150 := Tropic.Lin.radd _ _ _ _ q146 _ _ q147 _ _ q148 q149
   have q151 := Tropic.Lin.rzPlus _ _ _ q145 _ (Tropic.Lin.rzNeg _ _ _ q150)
   have q152 := Tropic.spot_intro Mist.kit q54 47 (Tropic.Op.sub Mist.kit q46 q52) 589 rfl rfl
   have q153 := Tropic.Lin.radd _ _ _ _ q152 _ _ q147 _ _ q133 (Tropic.Op.subRow Mist.kit q46 q52)
   have q154 := Tropic.spot_intro Mist.kit q54 48 (Tropic.Op.sub Mist.kit q46 (Real.log q44)) 589 rfl rfl
   have q155 := Tropic.Lin.radd _ _ _ _ q154 _ _ q121 _ _ q133 (Tropic.Op.subRow Mist.kit q46 (Real.log q44))
   have q156 := Tropic.Lin.rzPlus _ _ _ q153 _ (Tropic.Lin.rzTimes _ _ _ q155 2)
   have q157 := Tropic.Lin.rzPlus _ _ _ q144 _ (Tropic.Lin.rzPlus _ _ _ q151 _ q156)
   have q158 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q102) _ (Tropic.Lin.rzPlus _ _ _ q128 _ q157)
   have q159 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q160 := Tropic.Lin.times Mist.kit q54 true q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 7))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q59 q159) 4
   have q161 := Tropic.Lin.plus Mist.kit q54 true q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 0)) (Tropic.Pack.spot
     (Nat.pow 589 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 3)) (Tropic.Pack.spot
     (Nat.pow 589 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 2))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 5)) (Tropic.Pack.spot (Nat.pow 589 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 7))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 8)) (Tropic.Pack.spot (Nat.pow 589 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 9)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 10)) (Tropic.Pack.spot (Nat.pow 589 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 589 9))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 4)) (Tropic.Pack.spot (Nat.pow 589 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 589 12)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 13)) (Tropic.Pack.spot (Nat.pow 589 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 12))))) 2))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 15)) (Tropic.Pack.spot (Nat.pow 589 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 589 7))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 14)) (Tropic.Pack.spot (Nat.pow 589 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 17)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 18)) (Tropic.Pack.spot (Nat.pow 589 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 17))))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 21)) 56))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 0)) (Tropic.Pack.spot (Nat.pow 589 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 22))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 589 23)) (Tropic.Pack.spot (Nat.pow 589 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 22)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 589 25)) (Tropic.Pack.spot (Nat.pow 589 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 19))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 589 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 21)) 36)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 589 27)) (Tropic.Pack.spot (Nat.pow 589 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 28))
     (Tropic.Pack.spot (Nat.pow 589 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 30)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 31)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 29)) 18)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 6)) (Tropic.Pack.spot (Nat.pow 589 31)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 32)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 33)) (Tropic.Pack.spot (Nat.pow 589 34))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 589 32))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 35)) (Tropic.Pack.spot (Nat.pow 589 34))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 589 36)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 37)) (Tropic.Pack.spot (Nat.pow 589 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 36)))) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 38)) (Tropic.Pack.spot (Nat.pow 589 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 29)))) 40)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 30)) (Tropic.Pack.spot (Nat.pow 589 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 40)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 41)) (Tropic.Pack.spot (Nat.pow 589 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 40))))) 3) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 43)) (Tropic.Pack.spot (Nat.pow 589 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 8)))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 589 30)) (Tropic.Pack.spot (Nat.pow 589 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 44)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 45)) (Tropic.Pack.spot
     (Nat.pow 589 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 44)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 47)) (Tropic.Pack.spot (Nat.pow 589 46))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 589 39)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 48)) (Tropic.Pack.spot (Nat.pow 589 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 39)))) 2))))))
     (Tropic.Lin.ofZero _ _ true q34 _ q158) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 7))) 4) q160
   let q164 : ℝ := Tropic.Op.sub Mist.kit q26 q31
   have q168 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) L.c
   have q170 := fun (q167 : ¬Tropic.Good Mist.kit true false L.c) => @Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q168 (@pos E _ j qi1 H w P L) (Tropic.Step.sign_cover _ _ q167)
   have q171 := Tropic.Step.prod_sign Mist.kit L.c q29 q31 (@Eq.refl ℝ q31) false false (Classical.byContradiction q170) (Tropic.Step.pow_even Mist.kit q7 q29 28 rfl)
   have q173 := Tropic.Step.inv_good Mist.kit q6 q23 rfl true false
   have q174 := Iff.mpr q173 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q197 := Tropic.Step.inv_good Mist.kit q6 q23 rfl true true
   have q198 := Tropic.Step.inv_good Mist.kit q6 q23 rfl false false
   have q208 := fun (q206 : Tropic.Good Mist.kit false false L.c) => @Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q168 (@pos E _ j qi1 H w P L) (Tropic.Step.of_zero Mist.kit L.c true q206)
   have q210 := @Iff.mp (1 ≤ q5 * M ^ 18 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q44 q41)) (Tropic.Op.leSub Mist.kit q44 q41) (far _ hx)
   have q211 := Tropic.Step.inv_good Mist.kit q5 q13 rfl true false
   have q213 := Tropic.Step.inv_good Mist.kit q5 q13 rfl true true
   have q216 := fun (q212 : ¬Tropic.Good Mist.kit true false q13) => have q214 := (Tropic.Step.prod_sign Mist.kit q5 q39 q41 (@Eq.refl ℝ q41) true false (Iff.mp q213 (Tropic.Step.sign_cover _ _ q212))
     (Tropic.Step.pow_even Mist.kit M q39 9 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 q41 true q210 q214) :)
   have q222 := fun (q209 : Tropic.Good Mist.kit false false q29) => have q217 := (@Iff.mp (Tropic.Good Mist.kit false false q29) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q29 55 rfl) q209 :);
     have q218 := (And.left (Iff.mp (And.left (Mist.powFacts M j)) q217) :); have q219 := (@Iff.mpr (Tropic.Good Mist.kit false false q39) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q39 17 rfl) q218 :);
     have q220 := (Tropic.Step.prod_sign _ _ _ q41 rfl _ _ (Iff.mp q211 (Classical.byContradiction q216)) (Tropic.Step.of_zero Mist.kit q39 true q219) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 q41 true q210 q220) :)
   have q223 := Tropic.Step.prod_nz Mist.kit L.c q29 q31 rfl q208 q222
   have q224 := Tropic.Step.of_zero Mist.kit q33 true (Mist.Rule.log_mul _ _ _ rfl q223)
   have q225 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 23))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q89 q224) 2
   let q232 := Model.rho E.toModel w H.b
   have q233 := @Iff.mp (q232 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q232 q44)) (Tropic.Op.leSub Mist.kit q232 q44) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q235 := fun (q231 : ¬Tropic.Good Mist.kit true false q44) => Mist.Rule.bridge_np q232 q44 true q233 q231 (@And.left _ _ (@Model.rho_basic _ w _))
   have q236 := @Iff.mp (1 ≤ q37) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q44 q37)) (Tropic.Op.leSub Mist.kit q44 q37) (And.left (Geo.slack_basic E w))
   have q238 := fun (q230 : ¬Tropic.Good Mist.kit true false q37) => Mist.Rule.bridge_np q44 q37 true q236 q230 (Classical.byContradiction q235)
   let q239 := Model.rho E.toModel w (X - P)
   let q240 : ℝ := Tropic.Op.mul Mist.kit q37 q5
   have q241 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q239 q240)) (Tropic.Op.leSub Mist.kit q239 q240) (And.right (Geo.delta_compare E w (X - P)))
   let q243 : ℝ := Tropic.Op.mul Mist.kit q37 q239
   have q245 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q243)) (Tropic.Op.leSub Mist.kit q5 q243) (@And.left _ _ (Geo.delta_compare E w (X - P)))
   have q248 := fun (q229 : Tropic.Good Mist.kit false false q37) => have q242 := (Tropic.Step.prod_sign _ _ _ q240 rfl _ _ (Tropic.Step.of_zero Mist.kit q37 true q229) (Iff.mp q211 (Classical.byContradiction q216)) :);
     have q244 := (Tropic.Step.prod_sign Mist.kit q37 q239 q243 (@Eq.refl ℝ q243) false true (Classical.byContradiction q238) (Mist.Rule.bridge_nn q239 q240 true q241 q242) :);
     have q246 := (Tropic.Step.prod_sign Mist.kit q5 q39 q41 rfl true false (Mist.Rule.bridge_nn q5 q243 true q245 q244) (Tropic.Step.pow_even Mist.kit M q39 9 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 q41 true q210 q246) :)
   have q255 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q45 q51)) (Tropic.Op.leSub Mist.kit q45 q51) (@And.right _ _ (@Geo.delta_compare E w q3))
   have q257 := fun (q254 : ¬Tropic.Good Mist.kit true false q51) => Mist.Rule.bridge_np q45 q51 true q255 q254 (And.left (Model.rho_basic E.toModel w q3))
   have q266 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q35)) (Tropic.Op.leSub Mist.kit q2 q35) hb
   have q274 := fun (q269 : Tropic.Good Mist.kit true true q37) => have q270 := (Tropic.Step.prod_sign _ _ _ q240 rfl _ _ q269 (Iff.mp q211 (Classical.byContradiction q216)) :); have q271 := (Tropic.Step.prod_sign Mist.kit q37 q239 q243
     (@Eq.refl ℝ q243) false true (Classical.byContradiction q238) (Mist.Rule.bridge_nn q239 q240 true q241 q270) :); have q272 := (Tropic.Step.prod_sign Mist.kit q5 q39 q41 rfl true false (Mist.Rule.bridge_nn q5 q243 true q245 q271)
     (Tropic.Step.pow_even Mist.kit M q39 9 rfl) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 q41 true q210 q272) :)
   have q275 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q37 M)) (Tropic.Op.leSub Mist.kit q37 M) (@Budget.slack _ _ _ qi1 _ _ _ _ h)
   have q276 := Tropic.Lin.ofGood Mist.kit q54 true q34 true (Tropic.Op.sub Mist.kit q38 (Real.log M)) (Tropic.Pack.spot (Nat.pow 589 28)) q107 (Mist.Rule.bridge_lr q37 M false q275 q274)
   have q277 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 28))) q276 4
   have q281 := Tropic.Step.inv_good Mist.kit q5 q13 rfl false false
   have q289 := fun (q286 : Tropic.Good Mist.kit false false q39) => have q287 := (Tropic.Step.prod_sign _ _ _ q41 rfl _ _ (Iff.mp q211 (Classical.byContradiction q216)) (Tropic.Step.of_zero Mist.kit q39 true q286) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 q41 true q210 q287) :)
   have q293 := Tropic.Step.of_zero Mist.kit (Real.log q44) false Real.log_one
   have q294 := Tropic.Lin.times Mist.kit q54 true q34 (Tropic.Pack.spot (Nat.pow 589 36)) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q121 q293) 2
   have q296 := Mist.Rule.bridge_lr q44 q41 false q210 (Tropic.Step.pos_one Mist.kit)
   have q297 := Tropic.Lin.ofGood _ _ true q34 true _ _ q122 q296
   have q298 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 35))) q297 2
   have q299 := @Iff.mp (1 ≤ q6) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q44 q6)) (Tropic.Op.leSub Mist.kit q44 q6) (hl _ hx hne)
   have q300 := Mist.Rule.bridge_lr q44 q6 false q299 (Tropic.Step.pos_one Mist.kit)
   have q301 := Tropic.Lin.ofGood _ _ true q34 true _ _ q125 q300
   have q302 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 37))) q301 2
   have q303 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
   have q304 := @le_self_pow₀ _ _ _ _ _ Real.instZeroLEOneClass q303 (@Budget.one _ _ _ _ qi1 _ _ _ h) (LT.lt.ne' (@j_pos E _ j qi1 H))
   have q305 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q7)) (Tropic.Op.leSub Mist.kit M q7) q304
   have q309 := fun (q307 : ¬Tropic.Good Mist.kit true false M) => Mist.Rule.bridge_np q37 M true q275 q307 (Classical.byContradiction q238)
   have q314 := fun (q306 : Tropic.Good Mist.kit true true M) => have q310 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q309) q306 :); have q311 := (@Iff.mpr (Tropic.Good Mist.kit false false q39)
     (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q39 17 rfl) q310 :); have q312 := (Tropic.Step.prod_sign _ _ _ q41 rfl _ _ (Iff.mp q211 (Classical.byContradiction q216))
     (Tropic.Step.of_zero Mist.kit q39 true q311) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 q41 true q210 q312) :)
   have q315 := Tropic.Lin.ofGood Mist.kit q54 true q34 true (Tropic.Op.sub Mist.kit (Real.log M) (Real.log q7)) (Tropic.Pack.spot (Nat.pow 589 38)) q129 (Mist.Rule.bridge_lr M q7 false q305 q314)
   have q316 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 38))) q315 40
   have q317 := Tropic.Lin.plus _ _ _ _ _ q298 _ (Tropic.Lin.plus _ _ _ _ _ q302 _ q316)
   have q320 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q48)) (Tropic.Op.leSub Mist.kit q4 q48) (@And.left _ _ (@Geo.delta_compare E w q3))
   have q346 := @Iff.mp (q45 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q45 q44)) (Tropic.Op.leSub Mist.kit q45 q44) (@And.left _ _ (@And.right _ _ (Model.rho_basic E.toModel w q3)))
   have q356 := fun (q354 : Tropic.Good Mist.kit true true q31) => Tropic.Step.prod_nz Mist.kit L.c q29 q31 rfl q208 q222 (Tropic.Step.sign_zero _ _ q171 q354)
   have q358 := fun (q1 : (¬L.c * q2 * (q4 / q5) / q6 ≤ L.c * q7 ^ 56 :)) => have q166 := (fun (q163 : Tropic.Good Mist.kit true true q164) => have q165 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q164)
     (Tropic.Op.leSub Mist.kit q26 q31) q163 :); (q1 q165 :) :); have q176 := (fun (q162 : Tropic.Good Mist.kit false false q10) => have q172 := (Tropic.Step.prod_left Mist.kit q10 q16 q20 (@Eq.refl ℝ q20) q162 :);
     have q175 := (Tropic.Step.prod_sign _ _ _ q26 (Tropic.Op.divRow Mist.kit q20 q6) _ _ (Tropic.Step.of_zero Mist.kit q20 true q172) q174 :); (Mist.Rule.bridge_pn q26 q31 false q166 q171 q175 :) :);
     have q177 := (Tropic.Step.of_zero Mist.kit q12 false (Mist.Rule.log_mul _ _ _ rfl q176) :); have q178 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q54 3 q12 589 rfl rfl) q177 :);
     have q179 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 589 3)) q178 2 :); have q183 := (fun (q180 : Tropic.Good Mist.kit false false q16) => have q181 := (Tropic.Step.prod_right Mist.kit q10 q16 q20 (@Eq.refl ℝ q20) q180 :);
     have q182 := (Tropic.Step.prod_sign _ _ _ q26 (Tropic.Op.divRow Mist.kit q20 q6) _ _ (Tropic.Step.of_zero Mist.kit q20 true q181) q174 :); (Mist.Rule.bridge_pn q26 q31 false q166 q171 q182 :) :); have q184 := (Mist.Rule.log_mul _ _ _
     (Tropic.Op.divRow Mist.kit q4 q5) q183 :); have q185 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q64 (Tropic.Step.of_zero Mist.kit q18 false q184) :); have q186 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 589 10)) q185 2 :);
     have q187 := (Tropic.Lin.plus _ _ _ _ _ q161 _ (Tropic.Lin.plus _ _ _ _ _ q179 _ q186) :); have q190 := (fun (q188 : Tropic.Good Mist.kit false false q20) => have q189 := (Tropic.Step.prod_sign _ _ _ q26
     (Tropic.Op.divRow Mist.kit q20 q6) _ _ (Tropic.Step.of_zero Mist.kit q20 true q188) q174 :); (Mist.Rule.bridge_pn q26 q31 false q166 q171 q189 :) :); have q191 := (Tropic.Step.of_zero Mist.kit q22 false
     (Mist.Rule.log_mul _ _ _ rfl q190) :); have q192 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 589 13)) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q69 q191) 2 :); have q196 := (fun (q194 : ¬Tropic.Good Mist.kit true false q20) =>
     have q195 := (Tropic.Step.prod_sign _ q20 _ q26 (Tropic.Op.divRow Mist.kit q20 q6) true _ (Tropic.Step.sign_cover _ _ q194) q174 :); (Mist.Rule.bridge_pn q26 q31 false q166 q171 q195 :) :); have q201 := (fun
     (q193 : Tropic.Good Mist.kit false false q23) => have q199 := (Tropic.Step.of_zero Mist.kit q6 true (Iff.mp q198 q193) :); have q200 := (Tropic.Step.prod_sign _ _ _ q26 (Tropic.Op.divRow Mist.kit q20 q6) _ _
     (Classical.byContradiction q196) (Iff.mpr q197 q199) :); (Mist.Rule.bridge_pn q26 q31 false q166 q171 q200 :) :); have q202 := (Tropic.Step.prod_nz Mist.kit q20 q23 q26 (Tropic.Op.divRow Mist.kit q20 q6) q190 q201 :);
     have q203 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q20 q6) q202 :); have q204 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q78 (Tropic.Step.of_zero Mist.kit q28 false q203) :); have q205 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 589 18)) q204 2 :); have q253 := (fun (q249 : Tropic.Good Mist.kit false false q4) => have q250 := (Tropic.Step.prod_left Mist.kit q4 q13 q16 (Tropic.Op.divRow Mist.kit q4 q5) q249 :);
     have q251 := (Tropic.Step.prod_right Mist.kit q10 q16 q20 (@Eq.refl ℝ q20) q250 :); have q252 := (Tropic.Step.prod_sign _ _ _ q26 (Tropic.Op.divRow Mist.kit q20 q6) _ _ (Tropic.Step.of_zero Mist.kit q20 true q251) q174 :);
     (Mist.Rule.bridge_pn q26 q31 false q166 q171 q252 :) :); have q261 := (fun (q228 : ¬Tropic.Good Mist.kit true false q4) => have q258 := (Tropic.Step.prod_sign _ _ q4 q51 rfl _ true (Classical.byContradiction q238)
     (Tropic.Step.sign_cover _ _ q228) :); have q259 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q257) q258 :); (Tropic.Step.prod_nz Mist.kit q37 q4 q51 rfl q248 q253 q259 :) :); have q262 := (Tropic.Step.prod_sign _ _ _ q16
     (Tropic.Op.divRow Mist.kit q4 q5) _ _ (Classical.byContradiction q261) (Classical.byContradiction q216) :); have q265 := (fun (q226 : Tropic.Good Mist.kit true true q2) => have q227 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _
     (Classical.byContradiction q170) q226 :); have q263 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q227 q262 :); have q264 := (Tropic.Step.prod_sign _ _ _ q26 (Tropic.Op.divRow Mist.kit q20 q6) true _ q263 q174 :);
     (Mist.Rule.bridge_pn q26 q31 false q166 q171 q264 :) :); have q267 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q112 (Mist.Rule.bridge_lr q2 q35 false q266 q265) :); have q268 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 589 27))) q267 2 :); have q278 := (Tropic.Lin.plus _ _ _ _ _ q225 _ (Tropic.Lin.plus _ _ _ _ _ q268 _ q277) :); have q279 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q192 _ q205) _ q278 :);
     have q285 := (fun (q280 : Tropic.Good Mist.kit false false q5) => have q282 := (Tropic.Step.prod_right Mist.kit q4 q13 q16 (Tropic.Op.divRow Mist.kit q4 q5) (Iff.mpr q281 q280) :);
     have q283 := (Tropic.Step.prod_right Mist.kit q10 q16 q20 (@Eq.refl ℝ q20) q282 :); have q284 := (Tropic.Step.prod_sign _ _ _ q26 (Tropic.Op.divRow Mist.kit q20 q6) _ _ (Tropic.Step.of_zero Mist.kit q20 true q283) q174 :);
     (Mist.Rule.bridge_pn q26 q31 false q166 q171 q284 :) :); have q290 := (Tropic.Step.prod_nz Mist.kit q5 q39 q41 rfl q285 q289 :); have q291 := (Tropic.Step.of_zero Mist.kit q43 false (Mist.Rule.log_mul _ _ _ rfl q290) :);
     have q292 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 589 33)) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q115 q291) 2 :); have q295 := (Tropic.Lin.plus Mist.kit q54 true q34 (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 589 33)) 2) q292 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 36)) 2) q294 :); have q324 := (fun (q318 : Tropic.Good Mist.kit false false q45) => have q319 := (Tropic.Step.prod_sign _ _ _ q48 rfl _ _
     (Classical.byContradiction q238) (Tropic.Step.of_zero Mist.kit q45 true q318) :); have q321 := (Tropic.Step.prod_sign Mist.kit q37 q4 q51 (@Eq.refl ℝ q51) false true (Classical.byContradiction q238)
     (Mist.Rule.bridge_nn q4 q48 true q320 q319) :); have q322 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q257) q321 :); (Tropic.Step.prod_nz Mist.kit q37 q4 q51 rfl q248 q253 q322 :) :);
     have q325 := (Tropic.Step.prod_nz Mist.kit q37 q45 q48 rfl q248 q324 :); have q326 := (Tropic.Step.of_zero Mist.kit q50 false (Mist.Rule.log_mul _ _ _ rfl q325) :); have q327 := (Tropic.Lin.ofGood Mist.kit q54 true q34 false q50
     (Tropic.Pack.spot (Nat.pow 589 41)) q137 q326 :); have q328 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 589 41)) q327 3 :); have q333 := (fun (q329 : Tropic.Good Mist.kit true true q4) =>
     have q330 := (Tropic.Step.prod_sign _ _ _ q51 rfl _ _ (Classical.byContradiction q238) q329 :); have q331 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q257) q330 :);
     (Tropic.Step.prod_nz Mist.kit q37 q4 q51 rfl q248 q253 q331 :) :); have q334 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q141 (Mist.Rule.bridge_lr q4 q48 false q320 q333) :); have q335 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 589 43))) q334 3 :); have q336 := (Tropic.Step.prod_nz Mist.kit q37 q4 q51 rfl q248 q253 :); have q337 := (Tropic.Step.of_zero Mist.kit q53 false (Mist.Rule.log_mul _ _ _ rfl q336) :);
     have q338 := (Tropic.Lin.ofGood Mist.kit q54 true q34 false q53 (Tropic.Pack.spot (Nat.pow 589 45)) q146 q337 :); have q344 := (fun (q339 : Tropic.Good Mist.kit true true q45) => have q340 := (Tropic.Step.prod_sign _ _ _ q48 rfl _ _
     (Classical.byContradiction q238) q339 :); have q341 := (Tropic.Step.prod_sign Mist.kit q37 q4 q51 (@Eq.refl ℝ q51) false true (Classical.byContradiction q238) (Mist.Rule.bridge_nn q4 q48 true q320 q340) :);
     have q342 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q257) q341 :); (Tropic.Step.prod_nz Mist.kit q37 q4 q51 rfl q248 q253 q342 :) :); have q345 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q152
     (Mist.Rule.bridge_lr q45 q51 false q255 q344) :); have q347 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q154 (Mist.Rule.bridge_lr q45 q44 false q346 q344) :); have q348 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 589 48))) q347 2 :); have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 47))) q345 _ q348 :); have q350 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 589 45)) q338 _ q349 :);
     have q351 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q328 _ q335) _ q350 :); have q352 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q295 _ q317) _ q351 :); have q353 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q187 _ q279) _ q352 :); (Tropic.Lin.finish Mist.kit q54 true q34 true (Tropic.Pack.spot (Nat.pow 589 25)) (@Tropic.spot_intro _ _ 25 _ 589 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 0))
                                                           (Tropic.Pack.spot (Nat.pow 589 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 3)) (Tropic.Pack.spot (Nat.pow 589 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 2))))) 2) (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 5)) (Tropic.Pack.spot (Nat.pow 589 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 589 7))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 8)) (Tropic.Pack.spot
                                                           (Nat.pow 589 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 9)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 589 10)) (Tropic.Pack.spot (Nat.pow 589 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 9))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 4)) (Tropic.Pack.spot (Nat.pow 589 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 12)))) 2) (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 13)) (Tropic.Pack.spot (Nat.pow 589 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 589 12))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 589 15)) (Tropic.Pack.spot (Nat.pow 589 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 7))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 589 14)) (Tropic.Pack.spot (Nat.pow 589 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 17)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 18)) (Tropic.Pack.spot (Nat.pow 589 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 589 17))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 589 21)) 56))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 0))
                                                           (Tropic.Pack.spot (Nat.pow 589 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 22))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 589 23)) (Tropic.Pack.spot (Nat.pow 589 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 22)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 25)) (Tropic.Pack.spot (Nat.pow 589 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 19))))) 2)
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 589 21)) 36)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 27))
                                                           (Tropic.Pack.spot (Nat.pow 589 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 589 28)) (Tropic.Pack.spot (Nat.pow 589 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 30)))) 4) (Tropic.Pack.times (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 29)) 18)))) 2))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 6)) (Tropic.Pack.spot (Nat.pow 589 31))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 589 32)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 33)) (Tropic.Pack.spot (Nat.pow 589 34)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 32))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 35))
                                                           (Tropic.Pack.spot (Nat.pow 589 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 36)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 589 37)) (Tropic.Pack.spot (Nat.pow 589 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 36)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 38)) (Tropic.Pack.spot (Nat.pow 589 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 589 29)))) 40) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 30)) (Tropic.Pack.spot (Nat.pow 589 39))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 589 40)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 41))
                                                           (Tropic.Pack.spot (Nat.pow 589 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 40))))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 589 43)) (Tropic.Pack.spot (Nat.pow 589 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 8)))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 30)) (Tropic.Pack.spot (Nat.pow 589 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 44)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 45)) (Tropic.Pack.spot (Nat.pow 589 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 44)))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 47)) (Tropic.Pack.spot (Nat.pow 589 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 39))))
                                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 48)) (Tropic.Pack.spot (Nat.pow 589 36))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 589 39)))) 2)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 7))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 3)) 2)
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 10)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 13)) 2) (Tropic.Pack.times
                                                           (Tropic.Pack.spot (Nat.pow 589 18)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 23))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 27))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 28))) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 33)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 36)) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 35))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 37))) 2) (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 38))) 40)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 589 41)) 3) (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 43))) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 589 45)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 589 47))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 589 48))) 2)))))) q353 1 (@Tropic.checked _ q54 _ 589 rfl rfl)
                                                           (Mist.Rule.bridge_s q26 q31 false q166 q356) :)
   exact Classical.byContradiction q358)

end Dual

namespace Budget

private lemma separated (h : H.Budget w P M) (hm : 1 < M)
    (hp : 1 ≤ E.rho w P * M ^ 16) (n : Fin j) :
    w.v ((H.column (0,n)).eval P) ≤ (M ^ j) ^ 150 := by
  rcases eq_or_ne (d • P) 0 with hn|hn
  · let t : Grid d := ⟨P, hn⟩
    have ne : P ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                           have q4 := And.right (And.right (Model.rho_basic E.toModel w P))
                           let q5 := Tropic.Op.mul Mist.kit (Model.rho E.toModel w P) (Tropic.Op.pow Mist.kit M 16)
                           have q8 := fun (q1 : ¬P ≠ 0) => have q3 := (fun (q2 : ¬P = 0) => q1 (Iff.mpr (Iff.refl (¬P = 0)) q2) :); have q6 := (Tropic.Step.prod_left Mist.kit (Model.rho E.toModel w P) (Tropic.Op.pow Mist.kit M 16) q5 rfl
                             (Iff.mpr q4 (Classical.byContradiction q3)) :); have q7 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) hp) (Tropic.Step.of_zero _ _ true q6) :);
                             (Tropic.Step.pos_one _ q7 :)
                           exact Classical.byContradiction q8)
    have ht : t ≠ 0 := fun e => ne (congrArg Subtype.val e)
    have hv : (H.column (0,n)).Van P j := H.column_vanish (t := t) ht
    have := H.j_pos
    rw [(hv.mono (by omega : (1:ℤ) ≤ j)).eval_eq, map_zero]
    exact pow_nonneg (pow_nonneg (by linarith) _) _
  obtain ⟨L⟩ := H.dual_exists w P
  have hb := L.estimate (h.tiny.recenter 0) rfl hn h.clear (L.localize h hm hp) n
  rw [Disk.recenter_r] at hb
  have hr : (E.slack w ^ 40 / h.disk.r) ^ j ≤ (M ^ j) ^ 72 :=
    Dual.raise (by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q2 := (disk h).r
                    have q3 := Tropic.Op.divRow Mist.kit (Tropic.Op.pow Mist.kit (Geo.slack E w) 40) q2
                    have q4 := Tropic.Step.pow_even Mist.kit (Geo.slack E w) (Tropic.Op.pow Mist.kit (Geo.slack E w) 40) 20 rfl
                    have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                    have q7 := Tropic.Step.inv_good Mist.kit q2 (Tropic.Op.inv Mist.kit q2) rfl true true
                    have q9 := fun (q5 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit q2)) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q6 (@Disk.pos E w (disk h)) (Iff.mp q7 (Tropic.Step.sign_cover _ _ q5))
                    have q10 := Tropic.Step.prod_sign _ _ _ _ q3 false _ q4 (Classical.byContradiction q9)
                    have q11 := fun (q1 : (¬0 ≤ Geo.slack E w ^ 40 / q2 :)) => q1 q10
                    exact Classical.byContradiction q11)) (by rw [r]; (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1
                                                                       let q2 := Geo.slack E w
                                                                       let q3 : ℝ := Tropic.Op.pow Mist.kit q2 40
                                                                       let q4 := Real.log q2
                                                                       let q5 : ℝ := Tropic.Op.pow Mist.kit M 32
                                                                       let q6 : ℝ := Tropic.Op.inv Mist.kit q5
                                                                       let q7 : ℝ := Tropic.Op.inv Mist.kit q6
                                                                       let q8 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)
                                                                       let q9 : ℝ := Tropic.Op.div Mist.kit q3 q6
                                                                       let q10 := Real.log q9
                                                                       let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
                                                                       let q12 : ℝ := Tropic.Op.pow Mist.kit M 72
                                                                       let q13 : ℝ := Tropic.Op.sub Mist.kit q10 (Real.log q12)
                                                                       let q14 : (Tropic.Basis Mist.kit) := { base := 325, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Real.log M)
                                                                                                                (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 8
                                                                         (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q8) fun h => q11)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10)
                                                                         fun h => Real.log q12) (Tropic.fork Mist.kit 11 (fun h => q13) fun h => Tropic.Op.sub Mist.kit q4 (Real.log M)))) }
                                                                       have q15 := Tropic.spot_intro Mist.kit q14 0 (Real.log q3) 325 rfl rfl
                                                                       have q16 := Tropic.Lin.rscale _ _ _ _ q15 _ _ (Tropic.spot_intro Mist.kit q14 1 q4 325 rfl rfl) _ _ (Mist.Rule.log_pow q2 40)
                                                                       have q17 := Tropic.spot_intro Mist.kit q14 2 (Real.log q5) 325 rfl rfl
                                                                       have q18 := Tropic.spot_intro Mist.kit q14 3 (Real.log M) 325 rfl rfl
                                                                       have q19 := Tropic.Lin.rscale Mist.kit q14 (Real.log q5) (Tropic.Pack.spot (Nat.pow 325 2)) q17 (Real.log M) (Tropic.Pack.spot (Nat.pow 325 3)) q18 1 32
                                                                         (Mist.Rule.log_pow M 32)
                                                                       have q20 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 325 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 325 3)) 32))) q19
                                                                       have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q20
                                                                       have q22 := Tropic.spot_intro Mist.kit q14 4 (Real.log q6) 325 rfl rfl
                                                                       have q23 := Tropic.spot_intro Mist.kit q14 5 (Tropic.Step.zero Mist.kit) 325 rfl rfl
                                                                       have q24 := Tropic.Lin.radd _ _ _ _ q22 _ _ q17 _ _ q23 (Mist.Rule.log_inv q5)
                                                                       have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 _ _ (@Tropic.spot_intro _ q14 6 _ 325 rfl rfl) _ _ q22 _ _ q23
                                                                         (@Mist.Rule.log_inv q6)))
                                                                       have q26 := Tropic.Lin.radd _ _ _ _ q15 _ _ (@Tropic.spot_intro _ q14 6 _ 325 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 7 q8 325 rfl rfl) rfl
                                                                       have q27 := Tropic.Lin.radd Mist.kit q14 q11 (Tropic.Pack.spot (Nat.pow 325 8)) (Tropic.spot_intro Mist.kit q14 8 q11 325 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 325 9))
                                                                         (Tropic.spot_intro Mist.kit q14 9 q10 325 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 325 7)) (Tropic.spot_intro Mist.kit q14 7 q8 325 rfl rfl)
                                                                         (Tropic.Op.subRow Mist.kit q8 q10)
                                                                       have q28 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 8)) (Tropic.Pack.spot (Nat.pow 325 9))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 325 7)))) q27
                                                                       have q29 := Tropic.spot_intro Mist.kit q14 10 (Real.log q12) 325 rfl rfl
                                                                       have q30 := Tropic.Lin.rscale _ _ _ _ q29 _ _ q18 _ _ (Mist.Rule.log_pow M 72)
                                                                       have q31 := Tropic.spot_intro Mist.kit q14 11 q13 325 rfl rfl
                                                                       have q32 := Tropic.Lin.radd _ _ _ _ q31 _ _ q29 _ _ (Tropic.spot_intro Mist.kit q14 9 q10 325 rfl rfl) (Tropic.Op.subRow Mist.kit q10 (Real.log q12))
                                                                       have q33 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 11)) (Tropic.Pack.spot (Nat.pow 325 10))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 325 9)))) q32
                                                                       have q34 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit q4 (Real.log M)) 325 rfl rfl
                                                                       have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q14 1 q4 325 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log M))
                                                                       have q36 := Tropic.Lin.rzTimes Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 12)) (Tropic.Pack.spot (Nat.pow 325 3))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 325 1)))) q35 40
                                                                       have q37 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q36)
                                                                       have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28) _ q37
                                                                       have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q25) _ q38
                                                                       let q42 : ℝ := Tropic.Op.sub Mist.kit q9 q12
                                                                       have q50 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
                                                                       have q51 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q50 (And.left (Geo.slack_basic E w))
                                                                       have q53 := fun (q49 : Tropic.Good Mist.kit true true q2) => have q52 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q51 q49 :);
                                                                         (Tropic.Step.pos_one _ q52 :)
                                                                       have q54 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 M)) (Tropic.Op.leSub Mist.kit q2 M) (@slack _ _ _ qi1 _ _ _ _ h)
                                                                       have q55 := Tropic.Lin.ofGood Mist.kit q14 true q13 true (Tropic.Op.sub Mist.kit q4 (Real.log M)) (Tropic.Pack.spot (Nat.pow 325 12)) q34
                                                                         (Mist.Rule.bridge_lr q2 M false q54 q53)
                                                                       have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 325 12))) q55 40
                                                                       have q60 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) false false
                                                                       have q61 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) false false
                                                                       have q69 := fun (q1 : (¬q2 ^ 40 / (M ^ 32)⁻¹ ≤ M ^ 72 :)) => have q44 := (fun (q41 : Tropic.Good Mist.kit true true q42) => have q43 := (@Iff.mpr _
                                                                         (Tropic.Good Mist.kit true true q42) (Tropic.Op.leSub Mist.kit q9 q12) q41 :); (q1 q43 :) :); have q46 := (fun (q40 : Tropic.Good Mist.kit false false q9) =>
                                                                         Mist.Rule.bridge_pn q9 q12 false q44 (Tropic.Step.pow_even Mist.kit M q12 36 rfl) (Tropic.Step.of_zero Mist.kit q9 true q40) :); have q47 := (Mist.Rule.log_mul _ _ _
                                                                         (Tropic.Op.divRow Mist.kit q3 q6) q46 :); have q48 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q14 8 q11 325 rfl rfl)
                                                                         (Tropic.Step.of_zero Mist.kit q11 false q47) :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 325 8)) q48 _ q56 :);
                                                                         have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q39) _ q57 :); have q67 := (fun (q59 : Tropic.Good Mist.kit true true q12) =>
                                                                         have q62 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit M q12 36 rfl) q59 :); have q63 := (@Iff.mp (Tropic.Good Mist.kit false false q12)
                                                                         (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q12 71 rfl) q62 :); have q64 := (@Iff.mpr (Tropic.Good Mist.kit false false q5)
                                                                         (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q5 31 rfl) q63 :); have q65 := (Tropic.Step.prod_right Mist.kit q3 q7 q9
                                                                         (Tropic.Op.divRow Mist.kit q3 q6) (Iff.mpr q60 (Iff.mpr q61 q64)) :); (Mist.Rule.bridge_pn q9 q12 false q44 (Tropic.Step.pow_even Mist.kit M q12 36 rfl)
                                                                         (Tropic.Step.of_zero Mist.kit q9 true q65) :) :); (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 325 11))
                                                                                                                              (@Tropic.spot_intro _ _ 11 _ 325 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 325 0)) 1) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 325 1)) 40)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 325 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                              (Nat.pow 325 3)) 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 4))
                                                                                                                              (Tropic.Pack.spot (Nat.pow 325 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 325 5)))) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 6)) (Tropic.Pack.spot (Nat.pow 325 4)))
                                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 325 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 0)) (Tropic.Pack.spot (Nat.pow 325 6))) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.spot (Nat.pow 325 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                              (Nat.pow 325 8)) (Tropic.Pack.spot (Nat.pow 325 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 325 7))))))
                                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 325 10)) 1) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 325 3)) 72))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 11)) (Tropic.Pack.spot (Nat.pow 325 10))) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.spot (Nat.pow 325 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                              (Nat.pow 325 12)) (Tropic.Pack.spot (Nat.pow 325 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                              (Nat.pow 325 1)))) 40))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 325 8)) (Tropic.Pack.times
                                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 325 12))) 40))) q58 0 (@Tropic.checked _ q14 _ 325 rfl rfl)
                                                                                                                              (Mist.Rule.bridge_s q9 q12 false q44 q67) :)
                                                                       exact Classical.byContradiction q69))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (World.v w) (eval (column H (0, n)) P)
   let q3 := M ^ j
   let q4 : ℝ := Tropic.Op.pow Mist.kit q3 150
   let q5 := Real.log q4
   let q6 := Real.log q2
   let q7 : ℝ := Tropic.Op.sub Mist.kit q6 q5
   let q8 := DFunLike.coe (World.v w) (coeff L.g P)
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Op.add Mist.kit q6 q9
   let q11 : ℝ := Tropic.Op.mul Mist.kit q2 q8
   let q12 := Real.log q11
   let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
   let q14 : ℝ := Tropic.Op.pow Mist.kit q3 56
   let q15 : ℝ := Tropic.Op.add Mist.kit (Real.log L.c) (Real.log q14)
   let q16 : ℝ := Tropic.Op.mul Mist.kit L.c q14
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.sub Mist.kit q15 q17
   let q19 := (Geo.slack E w ^ 40 / (disk h).r) ^ j
   let q20 := Real.log q19
   let q21 : ℝ := Tropic.Op.add Mist.kit q17 q20
   let q22 : ℝ := Tropic.Op.mul Mist.kit q16 q19
   let q23 := Real.log q22
   let q24 : ℝ := Tropic.Op.sub Mist.kit q21 q23
   let q25 : ℝ := Tropic.Op.pow Mist.kit q3 72
   let q26 := Real.log q25
   let q27 : ℝ := Tropic.Step.one Mist.kit
   let q28 : ℝ := Tropic.Op.pow Mist.kit q3 20
   let q29 : ℝ := Tropic.Op.add Mist.kit q9 (Real.log q28)
   let q30 : ℝ := Tropic.Op.mul Mist.kit q8 q28
   let q31 := Real.log q30
   let q32 : ℝ := Tropic.Op.sub Mist.kit q29 q31
   let q33 : (Tropic.Basis Mist.kit) := { base := 357, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => q7))
                                            (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q10))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q13) (Tropic.fork Mist.kit 7 (fun h => q12)
                                            fun h => Real.log q14)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log L.c) fun h => q15) (Tropic.fork Mist.kit 11 (fun h => q18) fun h => q17)))) (Tropic.fork Mist.kit 19
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => q20) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q24)) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q23) fun h => Tropic.Op.sub Mist.kit q12 q23)
     (Tropic.fork Mist.kit 18 (fun h => q26) fun h => Tropic.Op.sub Mist.kit q20 q26))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q3)) (Tropic.fork Mist.kit 21 (fun h =>
     Real.log q27) fun h => Real.log q28)) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => q29) fun h => q32) (Tropic.fork Mist.kit 25 (fun h => q31) fun h => Tropic.Op.sub Mist.kit (Real.log L.c) q31)))) }
   have q34 := Tropic.spot_intro Mist.kit q33 1 (Real.log q3) 357 rfl rfl
   have q35 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q33 0 q5 357 rfl rfl) _ _ q34 _ _ (Mist.Rule.log_pow q3 150)
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 2 q7 357 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 0 q5 357 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 3 q6 357 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q5)
   have q37 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 2)) (Tropic.Pack.spot (Nat.pow 357 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 3)))) q36
   have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 6 q13 357 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 7 q12 357 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 5 q10 357 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
   have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 3 q6 357 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 4 q9 357 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 5 q10 357 rfl rfl) (@Eq.refl ℝ q10)
   have q40 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 3)) (Tropic.Pack.spot (Nat.pow 357 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 5)))) q39
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37) _ (Tropic.Lin.rzPlus _ _ _ q40 _ q38)
   have q42 := Tropic.spot_intro Mist.kit q33 9 (Real.log L.c) 357 rfl rfl
   have q43 := Tropic.spot_intro Mist.kit q33 8 (Real.log q14) 357 rfl rfl
   have q44 := Tropic.spot_intro Mist.kit q33 10 q15 357 rfl rfl
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 8 _ 357 rfl rfl) _ _ q34 1 56 (@Mist.Rule.log_pow q3 56))) _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q43 _ _ q44 rfl)
   have q46 := Tropic.spot_intro Mist.kit q33 12 q17 357 rfl rfl
   have q47 := Tropic.spot_intro Mist.kit q33 13 q20 357 rfl rfl
   have q48 := Tropic.spot_intro Mist.kit q33 14 q21 357 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit q33 11 q18 357 rfl rfl
   have q50 := Tropic.Lin.radd Mist.kit q33 q18 (Tropic.Pack.spot (Nat.pow 357 11)) q49 q17 (Tropic.Pack.spot (Nat.pow 357 12)) q46 q15 (Tropic.Pack.spot (Nat.pow 357 10)) q44 (Tropic.Op.subRow Mist.kit q15 q17)
   have q51 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 11)) (Tropic.Pack.spot (Nat.pow 357 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 10)))) q50
   have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q47 _ _ q48 rfl)
   have q53 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q52)
   have q54 := Tropic.spot_intro Mist.kit q33 15 q24 357 rfl rfl
   have q55 := Tropic.spot_intro Mist.kit q33 16 q23 357 rfl rfl
   have q56 := Tropic.Lin.radd Mist.kit q33 q24 (Tropic.Pack.spot (Nat.pow 357 15)) q54 q23 (Tropic.Pack.spot (Nat.pow 357 16)) q55 q21 (Tropic.Pack.spot (Nat.pow 357 14)) q48 (Tropic.Op.subRow Mist.kit q21 q23)
   have q57 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 15)) (Tropic.Pack.spot (Nat.pow 357 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 14)))) q56
   have q58 := Tropic.spot_intro Mist.kit q33 17 (Tropic.Op.sub Mist.kit q12 q23) 357 rfl rfl
   have q59 := Tropic.Lin.radd _ _ _ _ q58 _ _ q55 _ _ (Tropic.spot_intro Mist.kit q33 7 q12 357 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q23)
   have q60 := Tropic.spot_intro Mist.kit q33 18 q26 357 rfl rfl
   have q61 := Tropic.Lin.rscale _ _ _ _ q60 _ _ q34 _ _ (Mist.Rule.log_pow q3 72)
   have q62 := Tropic.spot_intro Mist.kit q33 19 (Tropic.Op.sub Mist.kit q20 q26) 357 rfl rfl
   have q63 := Tropic.Lin.radd _ _ _ _ q62 _ _ q60 _ _ q47 (Tropic.Op.subRow Mist.kit q20 q26)
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q61) _ q63
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q59) _ q64
   have q66 := Tropic.spot_intro Mist.kit q33 21 (Real.log q27) 357 rfl rfl
   have q67 := Tropic.Op.subRow Mist.kit (Real.log q27) (Real.log q3)
   have q68 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 20 _ 357 rfl rfl) _ _ q34 _ _ q66 q67
   have q69 := Tropic.spot_intro Mist.kit q33 22 (Real.log q28) 357 rfl rfl
   have q70 := Tropic.Lin.rscale _ _ _ _ q69 _ _ q34 _ _ (Mist.Rule.log_pow q3 20)
   have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q68 2) _ (Tropic.Lin.rzNeg _ _ _ q70)
   have q72 := Tropic.spot_intro Mist.kit q33 23 q29 357 rfl rfl
   have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 4 q9 357 rfl rfl) _ _ q69 _ _ q72 rfl
   have q74 := Tropic.spot_intro Mist.kit q33 24 q32 357 rfl rfl
   have q75 := Tropic.spot_intro Mist.kit q33 25 q31 357 rfl rfl
   have q76 := Tropic.Lin.radd Mist.kit q33 q32 (Tropic.Pack.spot (Nat.pow 357 24)) q74 q31 (Tropic.Pack.spot (Nat.pow 357 25)) q75 q29 (Tropic.Pack.spot (Nat.pow 357 23)) q72 (Tropic.Op.subRow Mist.kit q29 q31)
   have q77 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 24)) (Tropic.Pack.spot (Nat.pow 357 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 23)))) q76
   have q78 := Tropic.spot_intro Mist.kit q33 26 (Tropic.Op.sub Mist.kit (Real.log L.c) q31) 357 rfl rfl
   have q79 := Tropic.Lin.radd _ _ _ _ q78 _ _ q75 _ _ q42 (Tropic.Op.subRow Mist.kit (Real.log L.c) q31)
   have q80 := Tropic.Lin.rzPlus _ _ _ q73 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q79)
   have q81 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzPlus _ _ _ q71 _ q80)
   have q82 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q81)
   let q85 : ℝ := Tropic.Op.sub Mist.kit q2 q4
   have q91 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) L.c
   have q94 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit L.c q30)) (Tropic.Op.leSub Mist.kit L.c q30) (@Dual.reciprocal _ _ _ _ qi1 _ _ _ L h hn)
   have q96 := fun (q92 : ¬Tropic.Good Mist.kit true false q28) => have q93 := (Tropic.Step.prod_sign Mist.kit q8 q28 q30 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q92) :);
     (@Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L) (Mist.Rule.bridge_nn L.c q30 true q94 q93) :)
   have q99 := fun (q90 : Tropic.Good Mist.kit false false q8) => have q97 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ (Tropic.Step.of_zero Mist.kit q8 true q90) (Classical.byContradiction q96) :);
     (@Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L) (Mist.Rule.bridge_nn L.c q30 true q94 q97) :)
   have q106 := fun (q104 : Tropic.Good Mist.kit false false L.c) => @Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L) (Tropic.Step.of_zero Mist.kit L.c true q104)
   have q112 := fun (q107 : Tropic.Good Mist.kit false false q14) => have q108 := (@Iff.mp (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q14 55 rfl) q107 :);
     have q109 := (@Iff.mpr (Tropic.Good Mist.kit false false q28) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q28 19 rfl) q108 :); have q110 := (Tropic.Step.prod_sign _ q8 _ q30 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q28 true q109) :); (@Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L) (Mist.Rule.bridge_nn L.c q30 true q94 q110) :)
   have q113 := Tropic.Step.prod_nz Mist.kit L.c q14 q16 rfl q106 q112
   have q114 := Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q113)
   have q116 := Tropic.Step.prod_sign Mist.kit q2 q8 q11 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q119 := fun (q117 : ¬Tropic.Good Mist.kit true false L.c) => @Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L) (Tropic.Step.sign_cover _ _ q117)
   have q120 := Tropic.Step.prod_sign Mist.kit L.c q14 q16 (@Eq.refl ℝ q16) false false (Classical.byContradiction q119) (Tropic.Step.pow_even Mist.kit q3 q14 28 rfl)
   have q122 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q22)) (Tropic.Op.leSub Mist.kit q11 q22) hb
   have q139 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q19 q25)) (Tropic.Op.leSub Mist.kit q19 q25) hr
   have q141 := Tropic.Step.of_zero Mist.kit (Real.log q27) false Real.log_one
   have q142 := Tropic.Lin.ofGood Mist.kit q33 true q7 false (Real.log q27) (Tropic.Pack.spot (Nat.pow 357 21)) q66 q141
   have q143 := Tropic.Lin.times Mist.kit q33 true q7 (Tropic.Pack.spot (Nat.pow 357 21)) q142 2
   have q145 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
   have q146 := @one_le_pow₀ _ _ _ _ Real.instZeroLEOneClass q145 (@one _ _ _ _ qi1 _ _ _ h) j
   have q147 := @Iff.mp (1 ≤ M ^ j :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q3)) (Tropic.Op.leSub Mist.kit q27 q3) q146
   have q148 := Mist.Rule.bridge_lr q27 q3 false q147 (Tropic.Step.pos_one Mist.kit)
   have q149 := Tropic.spot_intro Mist.kit q33 20 (Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q3)) 357 rfl rfl
   have q150 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 20))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q149 q148) 2
   have q154 := fun (q151 : Tropic.Good Mist.kit false false q28) => have q152 := (Tropic.Step.prod_sign _ q8 _ q30 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q28 true q151) :);
     (@Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L) (Mist.Rule.bridge_nn L.c q30 true q94 q152) :)
   have q155 := Tropic.Step.prod_nz Mist.kit q8 q28 q30 rfl q99 q154
   have q156 := Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q155)
   have q157 := @Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L)
   have q158 := Tropic.Lin.ofGood _ _ true q7 true _ _ q78 (Mist.Rule.bridge_lr L.c q30 false q94 q157)
   have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 357 24)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q74 q156) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 26))) q158
   have q168 := fun (q162 : Tropic.Good Mist.kit true true q4) => have q163 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q3 q4 75 rfl) q162 :); have q164 := (@Iff.mp (Tropic.Good Mist.kit false false q4)
     (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q4 149 rfl) q163 :); have q165 := (@Iff.mpr (Tropic.Good Mist.kit false false q28) (Tropic.Good Mist.kit false false q3)
     (Tropic.Step.pow_zero_link Mist.kit q3 q28 19 rfl) q164 :); have q166 := (Tropic.Step.prod_sign _ q8 _ q30 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q28 true q165) :);
     (@Iff.mp (0 < L.c) (¬Tropic.Good Mist.kit true true L.c) q91 (@Dual.pos E _ j qi1 H w P L) (Mist.Rule.bridge_nn L.c q30 true q94 q166) :)
   have q170 := fun (q1 : (¬q2 ≤ q3 ^ 150 :)) => have q87 := (fun (q84 : Tropic.Good Mist.kit true true q85) => have q86 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q85) (Tropic.Op.leSub Mist.kit q2 q4) q84 :); (q1 q86 :) :);
     have q89 := (fun (q83 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q4 false q87 (Tropic.Step.pow_even Mist.kit q3 q4 75 rfl) (Tropic.Step.of_zero Mist.kit q2 true q83) :);
     have q100 := (Tropic.Step.prod_nz Mist.kit q2 q8 q11 rfl q89 q99 :); have q101 := (Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q100) :); have q102 := (Tropic.Lin.ofGood Mist.kit q33 true q7 true q13
     (Tropic.Pack.spot (Nat.pow 357 6)) (Tropic.spot_intro Mist.kit q33 6 q13 357 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 6))) q102 :); have q125 := (fun
     (q115 : Tropic.Good Mist.kit false false q19) => have q121 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q120 (Tropic.Step.of_zero Mist.kit q19 true q115) :); have q123 := (Tropic.Step.sign_zero _ _ q116
     (Mist.Rule.bridge_nn q11 q22 true q122 q121) :); (Tropic.Step.prod_nz Mist.kit q2 q8 q11 rfl q89 q99 q123 :) :); have q126 := (Tropic.Step.prod_nz Mist.kit q16 q19 q22 (@Eq.refl ℝ q22) q113 q125 :);
     have q127 := (Tropic.Step.of_zero Mist.kit q24 false (Mist.Rule.log_mul _ _ _ rfl q126) :); have q130 := (fun (q128 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit q2 q8 q11 rfl q89 q99
     (Tropic.Step.sign_zero _ _ q116 q128) :); have q131 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q58 (Mist.Rule.bridge_lr q11 q22 false q122 q130) :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 357 15))
     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q54 q127) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 17))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 357 11))
     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q49 q114) _ q132 :); have q138 := (fun (q134 : Tropic.Good Mist.kit true true q19) => have q135 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q120 q134 :); have q136 := (Tropic.Step.sign_zero _ _ q116
     (Mist.Rule.bridge_nn q11 q22 true q122 q135) :); (Tropic.Step.prod_nz Mist.kit q2 q8 q11 rfl q89 q99 q136 :) :); have q140 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q62 (Mist.Rule.bridge_lr q19 q25 false q139 q138) :);
     have q144 := (Tropic.Lin.plus Mist.kit q33 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 19))) q140 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 21)) 2) q143 :); have q160 := (Tropic.Lin.plus _ _ _ _ _ q144 _
     (Tropic.Lin.plus _ _ _ _ _ q150 _ q159) :); have q161 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q103 _ q133) _ q160 :);
     (Tropic.Lin.finish Mist.kit q33 true q7 true (Tropic.Pack.spot (Nat.pow 357 2)) (@Tropic.spot_intro _ _ 2 _ 357 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 1)) 150))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 357 2)) (Tropic.Pack.spot (Nat.pow 357 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 357 3)) (Tropic.Pack.spot (Nat.pow 357 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 6)) (Tropic.Pack.spot (Nat.pow 357 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 357 1)) 56)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 9)) (Tropic.Pack.spot (Nat.pow 357 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 10))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 11)) (Tropic.Pack.spot (Nat.pow 357 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 357 12)) (Tropic.Pack.spot (Nat.pow 357 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 15)) (Tropic.Pack.spot (Nat.pow 357 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 17))
        (Tropic.Pack.spot (Nat.pow 357 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 18)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 1)) 72)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 19)) (Tropic.Pack.spot (Nat.pow 357 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 13))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 20)) (Tropic.Pack.spot (Nat.pow 357 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 21)))) 2)
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 1)) 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 357 4)) (Tropic.Pack.spot (Nat.pow 357 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 357 24)) (Tropic.Pack.spot (Nat.pow 357 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 26)) (Tropic.Pack.spot (Nat.pow 357 25)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 9))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 15))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 19))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 357 21)) 2)) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 20))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 357 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 357 26))))))) q161 0
        (@Tropic.checked _ q33 _ 357 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q87 q168) :)
   exact Classical.byContradiction q170)

set_option maxHeartbeats 4000000 in
private lemma zero_column (h : H.Budget w P M) (hm : 1 < M) (n : Fin j) :
    w.v ((H.column (0,n)).eval P) ≤ (M ^ j) ^ 300 := by
  rcases le_or_gt 1 (E.rho w P * M ^ 16) with hp|hp
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (World.v w) (eval (column H (0, n)) P)
     let q3 := M ^ j
     let q4 : ℝ := Tropic.Op.pow Mist.kit q3 300
     let q5 := Real.log q4
     let q6 := Real.log q2
     let q7 : ℝ := Tropic.Op.sub Mist.kit q6 q5
     let q8 : ℝ := Tropic.Op.pow Mist.kit q3 150
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Step.one Mist.kit
     let q11 : (Tropic.Basis Mist.kit) := { base := 1211, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q7) fun h => q6))
                                              (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9) fun h => Tropic.Op.sub Mist.kit q6 q9) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q3))
       fun h => Real.log q10)) }
     have q12 := Tropic.spot_intro Mist.kit q11 1 (Real.log q3) 1211 rfl rfl
     have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q11 0 q5 1211 rfl rfl) _ _ q12 _ _ (Mist.Rule.log_pow q3 300)
     have q14 := Tropic.Lin.radd Mist.kit q11 q7 (Tropic.Pack.spot (Nat.pow 1211 2)) (Tropic.spot_intro Mist.kit q11 2 q7 1211 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 1211 0)) (Tropic.spot_intro Mist.kit q11 0 q5 1211 rfl rfl) q6
       (Tropic.Pack.spot (Nat.pow 1211 3)) (Tropic.spot_intro Mist.kit q11 3 q6 1211 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q5)
     have q15 := Tropic.Lin.rzNeg Mist.kit q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1211 2)) (Tropic.Pack.spot (Nat.pow 1211 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 3)))) q14
     have q16 := Tropic.spot_intro Mist.kit q11 5 (Tropic.Op.sub Mist.kit q6 q9) 1211 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro Mist.kit q11 4 q9 1211 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 3 q6 1211 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q9)
     have q18 := Tropic.spot_intro Mist.kit q11 7 (Real.log q10) 1211 rfl rfl
     have q19 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q3)
     have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 6 _ 1211 rfl rfl) _ _ q12 _ _ q18 q19
     have q21 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzTimes _ _ _ q20 150)
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q11 _ (@Tropic.Lin.rscale _ q11 q9 _ (@Tropic.spot_intro _ q11 4 q9 1211 rfl rfl) _ _ q12 1 150 (@Mist.Rule.log_pow q3 150))) _ q21
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15) _ q22
     let q25 : ℝ := Tropic.Op.sub Mist.kit q2 q4
     have q29 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q8)) (Tropic.Op.leSub Mist.kit q2 q8) (@separated _ _ _ _ qi1 _ _ _ h hm hp n)
     have q32 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
     have q33 := Tropic.Lin.ofGood Mist.kit q11 true q7 false (Real.log q10) (Tropic.Pack.spot (Nat.pow 1211 7)) q18 q32
     have q34 := Tropic.Lin.times Mist.kit q11 true q7 (Tropic.Pack.spot (Nat.pow 1211 7)) q33 150
     have q35 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
     have q36 := @one_le_pow₀ _ _ _ _ Real.instZeroLEOneClass q35 (@one _ _ _ _ qi1 _ _ _ h) j
     have q37 := @Iff.mp (1 ≤ M ^ j :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q3)) (Tropic.Op.leSub Mist.kit q10 q3) q36
     have q38 := Mist.Rule.bridge_lr q10 q3 false q37 (Tropic.Step.pos_one Mist.kit)
     have q39 := Tropic.spot_intro Mist.kit q11 6 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q3)) 1211 rfl rfl
     have q40 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 6))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q39 q38) 150
     have q41 := Tropic.Lin.plus Mist.kit q11 true q7 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1211 7)) 150) q34 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 6))) 150) q40
     have q50 := fun (q1 : (¬q2 ≤ q3 ^ 300 :)) => have q27 := (fun (q24 : Tropic.Good Mist.kit true true q25) => have q26 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q25) (Tropic.Op.leSub Mist.kit q2 q4) q24 :); (q1 q26 :) :);
       have q28 := (Mist.Rule.bridge_pn q2 q4 false q27 (Tropic.Step.pow_even Mist.kit q3 q4 150 rfl) :); have q30 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q16 (Mist.Rule.bridge_lr q2 q8 false q29 q28) :);
       have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 5))) q30 :); have q48 := (fun (q42 : Tropic.Good Mist.kit true true q4) =>
       have q43 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q3 q4 150 rfl) q42 :); have q44 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q3)
       (Tropic.Step.pow_zero_link Mist.kit q3 q4 299 rfl) q43 :); have q45 := (@Iff.mpr (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q8 149 rfl) q44 :);
       have q46 := (Mist.Rule.bridge_nn q2 q8 true q29 (Tropic.Step.of_zero Mist.kit q8 true q45) :); (Mist.Rule.bridge_pn q2 q4 false q27 (Tropic.Step.pow_even Mist.kit q3 q4 150 rfl) q46 :) :);
       (Tropic.Lin.finish Mist.kit q11 true q7 true (Tropic.Pack.spot (Nat.pow 1211 2)) (@Tropic.spot_intro _ _ 2 _ 1211 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 1211 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1211 1)) 300))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1211 2)) (Tropic.Pack.spot
          (Nat.pow 1211 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1211 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 1211 1)) 150)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1211 5)) (Tropic.Pack.spot (Nat.pow 1211 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 3))))
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1211 6)) (Tropic.Pack.spot (Nat.pow 1211 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 7)))) 150)))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 1211 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1211 7)) 150) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1211 6))) 150))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q41) 0
          (@Tropic.checked _ q11 _ 1211 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q27 q48) :)
     exact Classical.byContradiction q50)
  let D : Disk E w := ⟨0, (M ^ 8)⁻¹, by (set_option backward.isDefEq.respectTransparency false in
                                         have q4 := Tropic.Op.ltNot Mist.kit (Tropic.Step.one Mist.kit) M
                                         have q5 := Tropic.Op.leSub Mist.kit M (Tropic.Step.one Mist.kit)
                                         have q7 := fun (q3 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit M (Tropic.Step.one Mist.kit))) => have q6 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M
                                           (Tropic.Step.one Mist.kit))) q5 (Tropic.Step.sign_cover _ _ q3) :); (@Iff.mp (1 < M) _ q4 hm q6 :)
                                         have q8 := Tropic.Step.pow_zero_link Mist.kit M (Tropic.Op.pow Mist.kit M 8) 7 rfl
                                         have q9 := @Eq.refl ℝ (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 8))
                                         have q11 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 8))
                                         have q14 := Tropic.Step.pow_even Mist.kit M (Tropic.Op.pow Mist.kit M 8) 4 rfl
                                         have q15 := Iff.mpr (Tropic.Step.inv_good _ _ _ q9 true false) q14
                                         have q22 := fun (q1 : (¬0 < (M ^ 8)⁻¹ :)) => have q13 := (fun (q10 : ¬Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 8))) => have q12 := (@Iff.mpr (0 < (M ^ 8)⁻¹ :)
                                           (¬Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 8))) q11 q10 :); (q1 q12 :) :); have q16 := (Tropic.Step.sign_zero _ _ q15 (Classical.byContradiction q13) :);
                                           have q17 := (Iff.mp (Tropic.Step.inv_good _ _ _ q9 false false) q16 :); have q18 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 8))
                                           (Tropic.Good Mist.kit false false M) q8 q17 :); have q20 := (fun (q2 : ¬Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np M (Tropic.Step.one Mist.kit) false
                                           (Classical.byContradiction q7) q2 (Tropic.Step.of_zero Mist.kit M true q18) :); (Tropic.Step.pos_one _ (Classical.byContradiction q20) :)
                                         exact Classical.byContradiction q22), by (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1
                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                   let q3 := World.loss w 2
                                                                                   let q4 := q3 * (M ^ 8)⁻¹
                                                                                   let q5 : ℝ := Tropic.Op.pow Mist.kit M 8
                                                                                   let q6 : ℝ := Tropic.Op.inv Mist.kit q5
                                                                                   let q7 := Real.log q3
                                                                                   let q8 : ℝ := Tropic.Op.add Mist.kit q7 (Real.log q6)
                                                                                   let q9 : ℝ := Tropic.Op.mul Mist.kit q3 q6
                                                                                   let q10 := Real.log q9
                                                                                   let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
                                                                                   let q12 : ℝ := Tropic.Step.one Mist.kit
                                                                                   let q13 : ℝ := Tropic.Op.sub Mist.kit q10 (Real.log q12)
                                                                                   let q14 := Geo.slack E w
                                                                                   let q15 := Real.log q14
                                                                                   let q16 : (Tropic.Basis Mist.kit) := { base := 97, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5)
                                                                                                                            (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Real.log q6)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                                            (fun h => Tropic.Step.zero Mist.kit) fun h => q7) (Tropic.fork Mist.kit 5 (fun h => q8) fun h => q11)))
                                                                                                                            (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q10) (Tropic.fork Mist.kit 8 (fun h => q13) fun h =>
                                                                                     Real.log q12)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit q15 (Real.log M)) fun h => q15) (Tropic.fork Mist.kit 12
                                                                                     (fun h => Tropic.Op.sub Mist.kit (Real.log q12) q15) fun h => Tropic.Op.sub Mist.kit q7 q15))) }
                                                                                   have q17 := Tropic.spot_intro Mist.kit q16 0 (Real.log q5) 97 rfl rfl
                                                                                   have q18 := Tropic.spot_intro Mist.kit q16 1 (Real.log M) 97 rfl rfl
                                                                                   have q19 := Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ (Mist.Rule.log_pow M 8)
                                                                                   have q20 := Tropic.spot_intro Mist.kit q16 2 (Real.log q6) 97 rfl rfl
                                                                                   have q21 := Tropic.spot_intro Mist.kit q16 3 (Tropic.Step.zero Mist.kit) 97 rfl rfl
                                                                                   have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q17 _ _ q21 (Mist.Rule.log_inv q5)
                                                                                   have q23 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q22)
                                                                                   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 4 q7 97 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q16 5 q8 97 rfl rfl)
                                                                                     (@Eq.refl ℝ q8)
                                                                                   have q25 := Tropic.Lin.radd Mist.kit q16 q11 (Tropic.Pack.spot (Nat.pow 97 6)) (Tropic.spot_intro Mist.kit q16 6 q11 97 rfl rfl) q10 (Tropic.Pack.spot
                                                                                     (Nat.pow 97 7)) (Tropic.spot_intro Mist.kit q16 7 q10 97 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 97 5)) (Tropic.spot_intro Mist.kit q16 5 q8 97 rfl rfl)
                                                                                     (Tropic.Op.subRow Mist.kit q8 q10)
                                                                                   have q26 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 6)) (Tropic.Pack.spot (Nat.pow 97 7)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 5)))) q25
                                                                                   have q27 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
                                                                                   have q28 := Tropic.spot_intro Mist.kit q16 9 (Real.log q12) 97 rfl rfl
                                                                                   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 8 q13 97 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q16 7 q10 97 rfl rfl)
                                                                                     (Tropic.Op.subRow Mist.kit q10 (Real.log q12))
                                                                                   have q30 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 8)) (Tropic.Pack.spot (Nat.pow 97 9)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 7)))) q29
                                                                                   have q31 := Tropic.spot_intro Mist.kit q16 10 (Tropic.Op.sub Mist.kit q15 (Real.log M)) 97 rfl rfl
                                                                                   have q32 := Tropic.Lin.radd _ _ _ _ q31 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q16 11 q15 97 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log M))
                                                                                   have q33 := Tropic.Lin.rzTimes Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 10)) (Tropic.Pack.spot (Nat.pow 97 1)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 11)))) q32 8
                                                                                   have q34 := Tropic.spot_intro Mist.kit q16 12 (Tropic.Op.sub Mist.kit (Real.log q12) q15) 97 rfl rfl
                                                                                   have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q16 11 q15 97 rfl rfl) _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q12) q15)
                                                                                   have q36 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 13 _ 97 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 11 q15 97 rfl rfl) _ _
                                                                                     (Tropic.spot_intro Mist.kit q16 4 q7 97 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q15)
                                                                                   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q35 7) _ q36
                                                                                   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33) _ q37
                                                                                   have q39 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q38)
                                                                                   have q40 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                                                   have q41 := Tropic.Lin.ofGood Mist.kit q16 true q13 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 97 3)) q21 q40
                                                                                   let q44 : ℝ := Tropic.Op.sub Mist.kit q9 q12
                                                                                   have q47 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true false
                                                                                   have q48 := Iff.mpr q47 (Tropic.Step.pow_even Mist.kit M q5 4 rfl)
                                                                                   have q53 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) false false
                                                                                   have q55 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 M)) (Tropic.Op.leSub Mist.kit q14 M) (@slack _ _ _ qi1 _ _ _ _ h)
                                                                                   have q57 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q14)) (Tropic.Op.leSub Mist.kit q3 q14) (And.right (Geo.slack_basic E w))
                                                                                   have q65 := Tropic.Step.of_zero Mist.kit (Real.log q12) false Real.log_one
                                                                                   have q66 := Tropic.Lin.times Mist.kit q16 true q13 (Tropic.Pack.spot (Nat.pow 97 9)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q28 q65) 8
                                                                                   have q74 := @Iff.mp (1 ≤ q14) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q14)) (Tropic.Op.leSub Mist.kit q12 q14) (And.left
                                                                                     (Geo.slack_basic E w))
                                                                                   have q75 := Mist.Rule.bridge_lr q12 q14 false q74 (Tropic.Step.pos_one Mist.kit)
                                                                                   have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 12))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q34 q75) 7
                                                                                   have q79 := Tropic.Step.pos_one Mist.kit
                                                                                   have q82 := Tropic.spot_intro Mist.kit q16 13 (Tropic.Op.sub Mist.kit q7 q15) 97 rfl rfl
                                                                                   have q90 := fun (q1 : ¬q4 ≤ 1) => have q46 := (fun (q43 : ¬Tropic.Good Mist.kit true false q44) => have q45 := (@Iff.mpr (q4 ≤ 1)
                                                                                     (Tropic.Good Mist.kit true true q44) (Tropic.Op.leSub Mist.kit q9 q12) (Tropic.Step.sign_cover _ _ q43) :); (q1 q45 :) :); have q51 := (fun
                                                                                     (q42 : Tropic.Good Mist.kit false false q3) => have q49 := (Tropic.Step.prod_sign _ _ _ q9 (@Eq.refl ℝ q9) _ _
                                                                                     (Tropic.Step.of_zero Mist.kit q3 true q42) q48 :); (Mist.Rule.bridge_np q9 q12 false (Classical.byContradiction q46)
                                                                                     (Tropic.Step.pos_one Mist.kit) q49 :) :); have q60 := (fun (q52 : Tropic.Good Mist.kit false false q6) => have q54 := (@Iff.mp
                                                                                     (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q5 7 rfl) (Iff.mp q53 q52) :);
                                                                                     have q56 := (Mist.Rule.bridge_nn q14 M true q55 (Tropic.Step.of_zero Mist.kit M true q54) :); have q58 := (Tropic.Step.prod_sign Mist.kit q3 q6 q9
                                                                                     (@Eq.refl ℝ q9) true false (Mist.Rule.bridge_nn q3 q14 true q57 q56) q48 :); (Mist.Rule.bridge_np q9 q12 false (Classical.byContradiction q46)
                                                                                     (Tropic.Step.pos_one Mist.kit) q58 :) :); have q61 := (Tropic.Step.prod_nz Mist.kit q3 q6 q9 rfl q51 q60 :);
                                                                                     have q62 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q61) :); have q63 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                                                                                     (Tropic.spot_intro Mist.kit q16 6 q11 97 rfl rfl) q62 :); have q64 := (Tropic.Lin.plus Mist.kit q16 true q13 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 97 3))) q41 (Tropic.Pack.spot (Nat.pow 97 6)) q63 :); have q70 := (fun (q67 : Tropic.Good Mist.kit true true q14) =>
                                                                                     have q68 := (Tropic.Step.prod_sign Mist.kit q3 q6 q9 (@Eq.refl ℝ q9) true false (Mist.Rule.bridge_nn q3 q14 true q57 q67) q48 :);
                                                                                     (Mist.Rule.bridge_np q9 q12 false (Classical.byContradiction q46) (Tropic.Step.pos_one Mist.kit) q68 :) :);
                                                                                     have q71 := (Tropic.Lin.ofGood Mist.kit q16 true q13 true (Tropic.Op.sub Mist.kit q15 (Real.log M)) (Tropic.Pack.spot (Nat.pow 97 10)) q31
                                                                                     (Mist.Rule.bridge_lr q14 M false q55 q70) :); have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 10))) q71 8 :);
                                                                                     have q73 := (Tropic.Lin.plus Mist.kit q16 true q13 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 9)) 8) q66 (Tropic.Pack.times (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 97 10))) 8) q72 :); have q78 := (Classical.byContradiction q46 :); have q81 := (fun (q77 : Tropic.Good Mist.kit true true q3) =>
                                                                                     have q80 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ q77 q48 :); (Mist.Rule.bridge_np q9 q12 false q78 q79 q80 :) :);
                                                                                     have q83 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q82 (Mist.Rule.bridge_lr q3 q14 false q57 q81) :); have q84 := (Tropic.Lin.plus _ _ _ _ _ q76
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 13))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q64) _
                                                                                     (Tropic.Lin.plus _ _ _ _ _ q73 _ q84) :); have q88 := (fun (q86 : Tropic.Good Mist.kit true true q44) => q1 (@Iff.mpr _ _
                                                                                     (Tropic.Op.leSub Mist.kit q9 q12) q86) :); (Tropic.Lin.finish Mist.kit q16 true q13 true (Tropic.Pack.spot (Nat.pow 97 8))
                                                                                                                                   (@Tropic.spot_intro _ _ 8 _ 97 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 0)) 1)
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 1)) 8))) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 2)) (Tropic.Pack.spot (Nat.pow 97 0)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 97 4)) (Tropic.Pack.spot (Nat.pow 97 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 97 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 6))
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 97 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 5))))))) (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 8))
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 97 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 7))))) (Tropic.Pack.times
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 10)) (Tropic.Pack.spot (Nat.pow 97 1)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 11)))) 8)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 97 12)) (Tropic.Pack.spot (Nat.pow 97 11)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 9)))) 7) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 97 13)) (Tropic.Pack.spot (Nat.pow 97 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 97 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 3))) (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 97 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 97 9)) 8)
                                                                                                                                   (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 10))) 8)) (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 97 12))) 7) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 97 13)))))) q85 0 (@Tropic.checked _ q16 _ 97 rfl rfl)
                                                                                                                                   (Mist.Rule.bridge_s q9 q12 false q88 q79) :)
                                                                                   exact Classical.byContradiction q90)⟩
  have hq X (hx : X ∈ D) : H.Budget w X (M ^ 2) := by
    have hr : E.rho w X < (M ^ 8)⁻¹ := by simpa [D,Disk.mem_iff] using hx
    exact h.near (by (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q2 := Model.rho E.toModel w (X - P)
                      let q3 := q2 * M ^ 4
                      let q4 : ℝ := Tropic.Op.pow Mist.kit M 4
                      let q5 := Real.log q2
                      let q6 : ℝ := Tropic.Op.mul Mist.kit q2 q4
                      let q7 := Real.log q6
                      let q8 : ℝ := Tropic.Step.one Mist.kit
                      let q9 := Geo.slack E w
                      let q10 := Real.log q9
                      let q11 : ℝ := Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit M 8)
                      let q12 := Real.log q11
                      let q13 := Model.rho E.toModel w X
                      let q14 := Real.log q13
                      let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
                      let q16 := Model.rho E.toModel w P
                      let q17 : ℝ := Tropic.Op.sup Mist.kit q13 q16
                      let q18 := Real.log q17
                      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q20 := World.loss w 2
                      let q21 := Real.log q20
                      let q22 : ℝ := Tropic.Op.mul Mist.kit q20 q17
                      let q23 := Real.log q22
                      let q24 : ℝ := Tropic.Op.pow Mist.kit M 16
                      let q25 := Real.log q16
                      let q26 : ℝ := Tropic.Op.add Mist.kit q25 (Real.log q24)
                      let q27 : ℝ := Tropic.Op.mul Mist.kit q16 q24
                      let q28 := Real.log q27
                      let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
                      let q30 : ℝ := Tropic.Op.sub Mist.kit (Real.log q8) q28
                      let q31 : ℝ := Tropic.Op.sub Mist.kit q18 q25
                      let q32 : (Tropic.Basis Mist.kit) := { base := 489, env := Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) (Tropic.fork Mist.kit 1 (fun h =>
                                                               Real.log M) fun h => q5)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q5 (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
                                                               (Tropic.Op.add Mist.kit q5 (Real.log q4)) q7) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Tropic.Op.sub Mist.kit (Real.log q8) q7))) (Tropic.fork Mist.kit 10
                                                               (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit q10 (Real.log M)) (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log
                                                               (Tropic.Op.pow Mist.kit M 8))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => q12) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 13 (fun h => q15)
                                                               fun h => q14)))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit q5 (Real.log q8)) fun h =>
                        Tropic.Op.sub Mist.kit q18 q14) (Tropic.fork Mist.kit 17 (fun h => q18) fun h => q21)) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.add Mist.kit q21 q18) fun h => Tropic.Op.sub Mist.kit
                        (Tropic.Op.add Mist.kit q21 q18) q23) (Tropic.fork Mist.kit 21 (fun h => q23) fun h => Tropic.Op.sub Mist.kit q5 q23))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h =>
                        Tropic.Op.sub Mist.kit q21 q10) fun h => Real.log q24) (Tropic.fork Mist.kit 25 (fun h => q25) fun h => q26)) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => q29) fun h => q28) (Tropic.fork Mist.kit 29
                        (fun h => q30) fun h => q31)))) }
                      have q33 := Tropic.spot_intro Mist.kit q32 0 (Real.log q4) 489 rfl rfl
                      have q34 := Tropic.spot_intro Mist.kit q32 1 (Real.log M) 489 rfl rfl
                      have q35 := Tropic.Lin.rscale _ _ _ _ q33 _ _ q34 _ _ (Mist.Rule.log_pow M 4)
                      have q36 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) 7
                      have q37 := Tropic.spot_intro Mist.kit q32 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q4)) q7) 489 rfl rfl
                      have q38 := Tropic.spot_intro Mist.kit q32 3 (Tropic.Op.add Mist.kit q5 (Real.log q4)) 489 rfl rfl
                      have q39 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q4)) q7
                      have q40 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro Mist.kit q32 5 q7 489 rfl rfl) _ _ q38 q39
                      have q41 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) 7
                      have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.radd _ q32 q5 _ (@Tropic.spot_intro _ q32 2 q5 489 rfl rfl) _ _ q33 _ _ (@Tropic.spot_intro _ q32 3 _ 489 rfl rfl) rfl) 7) _ q41
                      have q43 := Tropic.spot_intro Mist.kit q32 7 (Real.log q8) 489 rfl rfl
                      have q44 := Tropic.spot_intro Mist.kit q32 6 (Tropic.Op.sub Mist.kit (Real.log q8) q7) 489 rfl rfl
                      have q45 := Tropic.Lin.radd _ _ _ _ q44 _ _ (Tropic.spot_intro Mist.kit q32 5 q7 489 rfl rfl) _ _ q43 (Tropic.Op.subRow Mist.kit (Real.log q8) q7)
                      have q46 := Tropic.spot_intro Mist.kit q32 8 (Tropic.Op.sub Mist.kit q10 (Real.log M)) 489 rfl rfl
                      have q47 := Tropic.Lin.radd _ _ _ _ q46 _ _ q34 _ _ (Tropic.spot_intro Mist.kit q32 9 q10 489 rfl rfl) (Tropic.Op.subRow Mist.kit q10 (Real.log M))
                      have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q45 7) _ (Tropic.Lin.rzTimes _ _ _ q47 4)
                      have q49 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.radd _ q32 q12 _ (@Tropic.spot_intro _ q32 11 q12 489 rfl rfl) _ _ (@Tropic.spot_intro _ q32 10 _ 489 rfl rfl) _ _
                        (@Tropic.spot_intro _ q32 12 _ 489 rfl rfl) (@Mist.Rule.log_inv _))) 4
                      have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.rscale _ q32 _ _ (@Tropic.spot_intro _ q32 10 _ 489 rfl rfl) _ _ q34 1 8 (@Mist.Rule.log_pow M 8)) 4) _ q49
                      have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q42) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
                      have q52 := Tropic.spot_intro Mist.kit q32 13 q15 489 rfl rfl
                      have q53 := Tropic.spot_intro Mist.kit q32 14 q14 489 rfl rfl
                      have q54 := Tropic.spot_intro Mist.kit q32 11 q12 489 rfl rfl
                      have q55 := Tropic.Lin.radd _ _ _ _ q52 _ _ q53 _ _ q54 (Tropic.Op.subRow Mist.kit q12 q14)
                      have q56 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) 4
                      have q57 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 15 _ 489 rfl rfl) _ _ q43 _ _ (Tropic.spot_intro Mist.kit q32 2 q5 489 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q8))
                      have q58 := Tropic.spot_intro Mist.kit q32 17 q18 489 rfl rfl
                      have q59 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 16 _ 489 rfl rfl) _ _ q53 _ _ q58 (Tropic.Op.subRow Mist.kit q18 q14)
                      have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q57 3) _ (Tropic.Lin.rzTimes _ _ _ q59 4)
                      have q61 := Tropic.spot_intro Mist.kit q32 21 q23 489 rfl rfl
                      have q62 := Tropic.spot_intro Mist.kit q32 20 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q21 q18) q23) 489 rfl rfl
                      have q63 := Tropic.spot_intro Mist.kit q32 19 (Tropic.Op.add Mist.kit q21 q18) 489 rfl rfl
                      have q64 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q21 q18) q23
                      have q65 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q62 _ _ q61 _ _ q63 q64)
                      have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.radd _ q32 q21 _ (@Tropic.spot_intro _ q32 18 q21 489 rfl rfl) q18 _ q58 _ _ (@Tropic.spot_intro _ q32 19 _ 489 rfl rfl) rfl) 4) _
                        (Tropic.Lin.rzTimes _ _ _ q65 4)
                      have q67 := Tropic.spot_intro Mist.kit q32 22 (Tropic.Op.sub Mist.kit q5 q23) 489 rfl rfl
                      have q68 := Tropic.Lin.radd _ _ _ _ q67 _ _ q61 _ _ (Tropic.spot_intro Mist.kit q32 2 q5 489 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q23)
                      have q69 := Tropic.spot_intro Mist.kit q32 18 q21 489 rfl rfl
                      have q70 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 23 _ 489 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 9 q10 489 rfl rfl) _ _ q69 (Tropic.Op.subRow Mist.kit q21 q10)
                      have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q68 4) _ (Tropic.Lin.rzTimes _ _ _ q70 4)
                      have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q60) _ (Tropic.Lin.rzPlus _ _ _ q66 _ q71)
                      have q73 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q72)
                      have q74 := Tropic.spot_intro Mist.kit q32 12 (Tropic.Step.zero Mist.kit) 489 rfl rfl
                      have q75 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                      have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 12))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q74 q75) 4
                      let q79 : ℝ := Tropic.Op.sub Mist.kit q8 q27
                      have q82 := fun (q78 : Tropic.Good Mist.kit true true q79) => have q80 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q79) (Tropic.Op.leSub Mist.kit q8 q27) q78 :);
                        (@Iff.mp (q16 * M ^ 16 < 1 :) _ (Tropic.Op.ltNot Mist.kit q27 q8) hp q80 :)
                      have q83 := Tropic.Step.prod_sign Mist.kit q16 q24 q27 rfl false false (@And.left _ _ (@Model.rho_basic _ w P)) (Tropic.Step.pow_even Mist.kit M q24 8 rfl)
                      let q97 : ℝ := Tropic.Op.sub Mist.kit q11 q13
                      have q99 := fun (q96 : Tropic.Good Mist.kit true true q97) => have q98 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q97) (Tropic.Op.leSub Mist.kit q11 q13) q96 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q13 q11) hr q98 :)
                      have q100 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q11) true true
                      have q101 := Tropic.Step.pow_zero_link Mist.kit M (Tropic.Op.pow Mist.kit M 8) 7 rfl
                      have q105 := fun (q95 : Tropic.Good Mist.kit false false q4) => have q102 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q4 3 rfl) q95 :);
                        have q103 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 8)) (Tropic.Good Mist.kit false false M) q101 q102 :);
                        (Mist.Rule.bridge_pn q11 q13 false q99 (@And.left _ _ (@Model.rho_basic _ w X)) (Iff.mpr q100 (Tropic.Step.of_zero _ _ true q103)) :)
                      have q109 := Tropic.Step.of_zero Mist.kit (Real.log q8) false Real.log_one
                      have q110 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 489 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q43 q109) 4
                      have q116 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q9)) (Tropic.Op.leSub Mist.kit q8 q9) (And.left (Geo.slack_basic E w))
                      have q118 := fun (q115 : Tropic.Good Mist.kit true true q9) => Mist.Rule.bridge_pn q8 q27 false q82 q83 (Mist.Rule.bridge_nn q8 q9 true q116 q115)
                      have q119 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 M)) (Tropic.Op.leSub Mist.kit q9 M) (@slack _ _ _ qi1 _ _ _ _ h)
                      have q120 := Tropic.Lin.ofGood _ _ true q15 true _ _ q46 (Mist.Rule.bridge_lr q9 M false q119 q118)
                      have q121 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 8))) q120 4
                      have q122 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q8)) (Tropic.Op.leSub Mist.kit q2 q8) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                      have q130 := Tropic.spot_intro Mist.kit q32 29 q30 489 rfl rfl
                      have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q32 _ (Tropic.Lin.rzNeg _ _ _ q35) 15) _ (@Tropic.Lin.rzPlus _ q32 _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.radd _ q32 q5 _
                        (Tropic.spot_intro Mist.kit q32 2 q5 489 rfl rfl) _ _ q33 _ _ q38 rfl) 15) _ (@Tropic.Lin.rzTimes _ q32 _ (Tropic.Lin.rzNeg _ _ _ q40) 15))
                      have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q32 _ q45 15) _ (@Tropic.Lin.rzTimes _ q32 _ (@Tropic.Lin.rscale _ q32 _ _ (@Tropic.spot_intro _ q32 24 _ 489 rfl rfl) _ _ q34 1 16
                        (@Mist.Rule.log_pow M 16)) 4)
                      have q133 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.radd _ q32 q25 _ (@Tropic.spot_intro _ q32 25 q25 489 rfl rfl) _ _ (@Tropic.spot_intro _ q32 24 _ 489 rfl rfl) q26 _
                        (@Tropic.spot_intro _ q32 26 q26 489 rfl rfl) rfl)) 4
                      have q134 := Tropic.spot_intro Mist.kit q32 27 q29 489 rfl rfl
                      have q135 := Tropic.spot_intro Mist.kit q32 28 q28 489 rfl rfl
                      have q136 := Tropic.spot_intro Mist.kit q32 26 q26 489 rfl rfl
                      have q137 := Tropic.Lin.radd Mist.kit q32 q29 (Tropic.Pack.spot (Nat.pow 489 27)) q134 q28 (Tropic.Pack.spot (Nat.pow 489 28)) q135 q26 (Tropic.Pack.spot (Nat.pow 489 26)) q136 (Tropic.Op.subRow Mist.kit q26 q28)
                      have q138 := Tropic.Lin.rzTimes Mist.kit q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 27)) (Tropic.Pack.spot (Nat.pow 489 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 26)))) q137 4
                      have q139 := Tropic.Lin.rzPlus _ _ _ q132 _ (Tropic.Lin.rzPlus _ _ _ q133 _ q138)
                      have q140 := Tropic.Lin.radd _ _ _ _ q130 _ _ q135 _ _ q43 (Tropic.Op.subRow Mist.kit (Real.log q8) q28)
                      have q141 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q140) 4
                      have q142 := Tropic.Lin.rzPlus _ _ _ q141 _ (Tropic.Lin.rzTimes _ _ _ q47 4)
                      have q143 := Tropic.spot_intro Mist.kit q32 30 q31 489 rfl rfl
                      have q144 := Tropic.spot_intro Mist.kit q32 25 q25 489 rfl rfl
                      have q145 := Tropic.Lin.radd _ _ _ _ q143 _ _ q144 _ _ q58 (Tropic.Op.subRow Mist.kit q18 q25)
                      have q146 := Tropic.Lin.rzTimes Mist.kit q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 30)) (Tropic.Pack.spot (Nat.pow 489 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 17)))) q145 4
                      have q147 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q57 11) _ q146
                      have q148 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q142 _ q147) _ (Tropic.Lin.rzPlus _ _ _ q66 _ q71)
                      have q149 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q131 _ q139) _ q148
                      have q155 := Mist.Rule.bridge_nn q17 q16 false (Tropic.Op.maxY Mist.kit q13 q16) (@And.left _ _ (@Model.rho_basic _ w P))
                      have q157 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q22)) (Tropic.Op.leSub Mist.kit q2 q22) (@And.left _ _ (@Model.rho_sub_rules _ w X P))
                      have q171 := fun (q167 : Tropic.Good Mist.kit false false q24) => have q168 := (@Iff.mp (Tropic.Good Mist.kit false false q24) (Tropic.Good Mist.kit false false M)
                        (Tropic.Step.pow_zero_link Mist.kit M q24 15 rfl) q167 :); have q169 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 8)) (Tropic.Good Mist.kit false false M) q101 q168 :);
                        (Mist.Rule.bridge_pn q11 q13 false q99 (@And.left _ _ (@Model.rho_basic _ w X)) (Iff.mpr q100 (Tropic.Step.of_zero _ _ true q169)) :)
                      have q175 := Tropic.Lin.ofGood _ _ true q30 true _ _ q46 (Mist.Rule.bridge_lr q9 M false q119 q118)
                      have q176 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 8))) q175 4
                      have q203 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q9)) (Tropic.Op.leSub Mist.kit q20 q9) (And.right (Geo.slack_basic E w))
                      have q233 := fun (q1 : ¬q3 < 1) => have q86 := (fun (q84 : ¬Tropic.Op.le Mist.kit q8 q6) => have q85 := (@Iff.mpr (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q6 q8) q84 :); (q1 q85 :) :); have q87 := (@Iff.mp _
                        (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q6)) (Tropic.Op.leSub Mist.kit q8 q6) (Classical.byContradiction q86) :); have q91 := (fun (q88 : ¬Tropic.Good Mist.kit true false q4) =>
                        have q89 := (Tropic.Step.prod_sign Mist.kit q2 q4 q6 rfl false true (@And.left _ _ (@Model.rho_basic _ w _)) (Tropic.Step.sign_cover _ _ q88) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83
                        (Mist.Rule.bridge_nn q8 q6 true q87 q89) :) :); have q94 := (fun (q77 : Tropic.Good Mist.kit false false q2) => have q92 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q77)
                        (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83 (Mist.Rule.bridge_nn q8 q6 true q87 q92) :) :); have q106 := (Tropic.Step.prod_nz Mist.kit q2 q4 q6 (@Eq.refl ℝ q6) q94 q105 :);
                        have q107 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q4)) q7) false (Mist.Rule.log_mul _ _ _ rfl q106) :); have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                        (Nat.pow 489 4)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q37 q107) 7 :); have q111 := (Mist.Rule.bridge_lr q8 q6 false q87 (Mist.Rule.bridge_pn q8 q27 false q82 q83) :); have q112 := (Tropic.Lin.times _ _ _ _
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 6))) (Tropic.Lin.ofGood _ _ true q15 true _ _ q44 q111) 7 :); have q113 := (Tropic.Lin.plus _ _ _ _ _ q108 _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q112) :);
                        have q114 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q76) _ q113 :); have q126 := (fun (q123 : Tropic.Good Mist.kit true true q2) => have q124 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ q123
                        (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83 (Mist.Rule.bridge_nn q8 q6 true q87 q124) :) :); have q127 := (Tropic.Lin.ofGood _ _ true q15 true _ _
                        (@Tropic.spot_intro _ q32 15 _ 489 rfl rfl) (Mist.Rule.bridge_lr q2 q8 false q122 q126) :); have q128 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 15))) q127 3 :);
                        have q150 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 489 4)) (@Tropic.Lin.ofGood _ q32 _ q30 _ _ _ q37 q107) 15 :); have q151 := (Tropic.Lin.plus _ _ _ _ _
                        (Tropic.Lin.ofZero _ _ true q30 _ q149) _ q150 :); have q152 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 6))) (Tropic.Lin.ofGood _ _ true q30 true _ _ q44 q111) 15 :);
                        have q160 := (fun (q154 : ¬Tropic.Good Mist.kit true false q20) => have q156 := (Tropic.Step.prod_sign Mist.kit q20 q17 q22 rfl true false (Tropic.Step.sign_cover _ _ q154) q155 :);
                        have q158 := (Tropic.Step.prod_sign Mist.kit q2 q4 q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q2 q22 true q157 q156) (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83
                        (Mist.Rule.bridge_nn q8 q6 true q87 q158) :) :); have q178 := (Tropic.Lin.ofGood _ _ true q30 true _ _ (@Tropic.spot_intro _ q32 15 _ 489 rfl rfl) (Mist.Rule.bridge_lr q2 q8 false q122 q126) :);
                        have q179 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 15))) q178 11 :); have q187 := (fun (q183 : Tropic.Good Mist.kit false false q20) =>
                        have q184 := (Tropic.Step.prod_sign Mist.kit q20 q17 q22 (@Eq.refl ℝ q22) true false (Tropic.Step.of_zero Mist.kit q20 true q183) q155 :); have q185 := (Tropic.Step.prod_sign Mist.kit q2 q4 q6
                        (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q2 q22 true q157 q184) (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83 (Mist.Rule.bridge_nn q8 q6 true q87 q185) :) :); have q192 := (fun
                        (q188 : Tropic.Good Mist.kit false false q17) => have q189 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Classical.byContradiction q160) (Tropic.Step.of_zero Mist.kit q17 true q188) :);
                        have q190 := (Tropic.Step.prod_sign Mist.kit q2 q4 q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q2 q22 true q157 q189) (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83
                        (Mist.Rule.bridge_nn q8 q6 true q87 q190) :) :); have q193 := (Tropic.Step.prod_nz Mist.kit q20 q17 q22 rfl q187 q192 :); have q194 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                        (Tropic.Op.add Mist.kit q21 q18) q23) false (Mist.Rule.log_mul _ _ _ rfl q193) :); have q195 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 489 20)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q62 q194) 4 :);
                        have q196 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q67 (Mist.Rule.bridge_lr q2 q22 false q157 q126) :); have q197 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 22))) q196 4 :);
                        have q202 := (fun (q198 : Tropic.Good Mist.kit true true q20) => have q199 := (Tropic.Step.prod_sign Mist.kit q20 q17 q22 (@Eq.refl ℝ q22) true false q198 q155 :);
                        have q200 := (Tropic.Step.prod_sign Mist.kit q2 q4 q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q2 q22 true q157 q199) (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83
                        (Mist.Rule.bridge_nn q8 q6 true q87 q200) :) :); have q204 := (Tropic.Lin.ofGood _ _ true q30 true _ _ (@Tropic.spot_intro _ q32 23 _ 489 rfl rfl) (Mist.Rule.bridge_lr q20 q9 false q203 q202) :);
                        have q205 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 23))) q204 4 :); have q206 := (Tropic.Lin.plus _ _ _ _ _ q195 _ (Tropic.Lin.plus _ _ _ _ _ q197 _ q205) :); have q213 := (fun
                        (q129 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q17 q13)) => have q161 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q13 q16 q129) :); have q166 := (fun
                        (q153 : Tropic.Good Mist.kit false false q16) => have q162 := (Mist.Rule.bridge_nn q17 q16 true q161 (Tropic.Step.of_zero Mist.kit q16 true q153) :); have q163 := (Tropic.Step.prod_sign Mist.kit q20 q17 q22
                        (@Eq.refl ℝ q22) false true (Classical.byContradiction q160) q162 :); have q164 := (Tropic.Step.prod_sign Mist.kit q2 q4 q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q2 q22 true q157 q163)
                        (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83 (Mist.Rule.bridge_nn q8 q6 true q87 q164) :) :); have q172 := (Tropic.Step.prod_nz Mist.kit q16 q24 q27 (@Eq.refl ℝ q27) q166 q171 :);
                        have q173 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q172) :); have q174 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 27)))
                        (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q134 q173) 4 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ q152 _ (Tropic.Lin.plus _ _ _ _ _ q174 _ q176) :); have q180 := (Mist.Rule.bridge_eq _ _
                        (Tropic.Op.maxComp Mist.kit q13 q16 q129) :); have q181 := (Tropic.Lin.ofGood Mist.kit q32 true q30 true q31 (Tropic.Pack.spot (Nat.pow 489 30)) q143 (Tropic.Step.of_zero Mist.kit q31 true q180) :);
                        have q182 := (Tropic.Lin.times Mist.kit q32 true q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 30))) q181 4 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q179 _ q182) _ q206 :);
                        have q208 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q151 _ q177) _ q207 :); have q211 := (fun (q209 : Tropic.Good Mist.kit true true q27) => Tropic.Step.prod_nz Mist.kit q16 q24 q27
                        (@Eq.refl ℝ q27) q166 q171 (Tropic.Step.sign_zero _ _ q83 q209) :); (Tropic.Lin.finish Mist.kit q32 true q30 true (Tropic.Pack.spot (Nat.pow 489 29)) q130 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                        (Tropic.Pack.spot (Nat.pow 489 1)) 4)))) 15) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 2)) (Tropic.Pack.spot (Nat.pow 489 0))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 489 3)))) 15) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 4)) (Tropic.Pack.spot (Nat.pow 489 5))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 489 3))))) 15))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 6)) (Tropic.Pack.spot (Nat.pow 489 5)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 7)))) 15) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 489 1)) 16))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 25)) (Tropic.Pack.spot (Nat.pow 489 24))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 489 26))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 27)) (Tropic.Pack.spot (Nat.pow 489 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 489 26)))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 29)) (Tropic.Pack.spot
                        (Nat.pow 489 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 7))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 8)) (Tropic.Pack.spot (Nat.pow 489 1)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 9)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 15)) (Tropic.Pack.spot (Nat.pow 489 7)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 2)))) 11) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 30)) (Tropic.Pack.spot (Nat.pow 489 25))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 489 17)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 18)) (Tropic.Pack.spot (Nat.pow 489 17)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 19)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 20)) (Tropic.Pack.spot (Nat.pow 489 21)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 19))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 22)) (Tropic.Pack.spot (Nat.pow 489 21)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 2)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 23)) (Tropic.Pack.spot (Nat.pow 489 9))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 489 18)))) 4))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 4)) 15)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 6))) 15) (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 27))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 8))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 15))) 11) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 30))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 20)) 4)
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 22))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 23))) 4))))) q208 3
                        (@Tropic.checked _ q32 _ 489 rfl rfl) (Mist.Rule.bridge_s q8 q27 false q82 q211) :) :); have q214 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q213) :); have q215 := (Tropic.Step.of_zero Mist.kit
                        (Tropic.Op.sub Mist.kit q18 q14) true q214 :); have q216 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro _ q32 16 _ 489 rfl rfl) q215 :); have q217 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 489 16))) q216 4 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ q121 _ (Tropic.Lin.plus _ _ _ _ _ q128 _ q217) :); have q219 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 489 20))
                        (@Tropic.Lin.ofGood _ q32 _ q15 _ _ _ q62 q194) 4 :); have q220 := (Tropic.Lin.ofGood _ _ true q15 true _ _ q67 (Mist.Rule.bridge_lr q2 q22 false q157 q126) :); have q221 := (Tropic.Lin.times _ _ _ _
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 22))) q220 4 :); have q222 := (Tropic.Lin.ofGood _ _ true q15 true _ _ (@Tropic.spot_intro _ q32 23 _ 489 rfl rfl) (Mist.Rule.bridge_lr q20 q9 false q203 q202) :);
                        have q223 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 23))) q222 4 :); have q224 := (Tropic.Lin.plus _ _ _ _ _ q219 _ (Tropic.Lin.plus _ _ _ _ _ q221 _ q223) :);
                        have q225 := (Tropic.Lin.plus _ _ _ _ _ q114 _ (Tropic.Lin.plus _ _ _ _ _ q218 _ q224) :); have q227 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q213) :); have q231 := (fun
                        (q226 : Tropic.Good Mist.kit true true q13) => have q228 := (Tropic.Step.prod_sign Mist.kit q20 q17 q22 (@Eq.refl ℝ q22) false true (Classical.byContradiction q160) (Mist.Rule.bridge_nn q17 q13 true q227 q226) :);
                        have q229 := (Tropic.Step.prod_sign Mist.kit q2 q4 q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q2 q22 true q157 q228) (Classical.byContradiction q91) :); (Mist.Rule.bridge_pn q8 q27 false q82 q83
                        (Mist.Rule.bridge_nn q8 q6 true q87 q229) :) :); (Tropic.Lin.finish Mist.kit q32 true q15 true (Tropic.Pack.spot (Nat.pow 489 13)) (@Tropic.spot_intro _ _ 13 _ 489 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                            (Nat.pow 489 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 1)) 4)))) 7) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 2)) (Tropic.Pack.spot (Nat.pow 489 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 3)))) 7)
                                                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 4)) (Tropic.Pack.spot (Nat.pow 489 5))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 489 3))))) 7))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 489 6)) (Tropic.Pack.spot (Nat.pow 489 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 7)))) 7) (Tropic.Pack.times (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 8)) (Tropic.Pack.spot (Nat.pow 489 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 9)))) 4))
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                            (Tropic.Pack.spot (Nat.pow 489 1)) 8))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 11))
                                                                            (Tropic.Pack.spot (Nat.pow 489 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 12))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 13)) (Tropic.Pack.spot (Nat.pow 489 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 489 11))))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 15)) (Tropic.Pack.spot
                                                                            (Nat.pow 489 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 2)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 489 16)) (Tropic.Pack.spot (Nat.pow 489 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 17)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 18)) (Tropic.Pack.spot (Nat.pow 489 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 489 19)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 20)) (Tropic.Pack.spot
                                                                            (Nat.pow 489 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 19))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 489 22)) (Tropic.Pack.spot (Nat.pow 489 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 2)))) 4) (Tropic.Pack.times
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 489 23)) (Tropic.Pack.spot (Nat.pow 489 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 489 18)))) 4))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 12))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                            (Nat.pow 489 4)) 7) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 7)) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 489 6))) 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 8))) 4) (Tropic.Pack.plus
                                                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 15))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 16))) 4)))
                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 489 20)) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 489 22))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 489 23))) 4))))) q225 3 (@Tropic.checked _ q32 _ 489 rfl rfl)
                                                                            (Mist.Rule.bridge_s q11 q13 false q99 q231) :)
                      exact Classical.byContradiction q233))
  have hD : P ∈ D := by
    change E.rho w (P-0) < (M ^ 8)⁻¹
    rw [sub_zero]; (set_option backward.isDefEq.respectTransparency false in
                    let q2 := Model.rho E.toModel w P
                    let q3 : ℝ := Tropic.Op.pow Mist.kit M 8
                    let q4 : ℝ := Tropic.Op.inv Mist.kit q3
                    let q5 := Real.log q4
                    let q6 := Real.log q2
                    let q7 : ℝ := Tropic.Op.pow Mist.kit M 16
                    let q8 : ℝ := Tropic.Op.add Mist.kit q6 (Real.log q7)
                    let q9 : ℝ := Tropic.Op.mul Mist.kit q2 q7
                    let q10 := Real.log q9
                    let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
                    let q12 : ℝ := Tropic.Step.one Mist.kit
                    let q13 : ℝ := Tropic.Op.sub Mist.kit (Real.log q12) q10
                    let q14 : (Tropic.Basis Mist.kit) := { base := 85, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => q5))
                                                             (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit q5 q6) fun h => q6))) (Tropic.fork Mist.kit 8
                      (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q8) fun h => q11)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => q13) (Tropic.fork Mist.kit 11 (fun h =>
                      Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log M) (Real.log q12)))) }
                    have q15 := Tropic.spot_intro Mist.kit q14 0 (Real.log q3) 85 rfl rfl
                    have q16 := Tropic.spot_intro Mist.kit q14 1 (Real.log M) 85 rfl rfl
                    have q17 := Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ (Mist.Rule.log_pow M 8)
                    have q18 := Tropic.spot_intro Mist.kit q14 3 (Tropic.Step.zero Mist.kit) 85 rfl rfl
                    have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 2 q5 85 rfl rfl) _ _ q15 _ _ q18 (Mist.Rule.log_inv q3)
                    have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q19
                    have q21 := Tropic.spot_intro Mist.kit q14 6 (Real.log q7) 85 rfl rfl
                    have q22 := Tropic.Lin.rscale _ _ _ _ q21 _ _ q16 _ _ (Mist.Rule.log_pow M 16)
                    have q23 := Tropic.spot_intro Mist.kit q14 4 (Tropic.Op.sub Mist.kit q5 q6) 85 rfl rfl
                    have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q14 5 q6 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q5 85 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q6)
                    have q25 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q22)
                    have q26 := Tropic.Lin.radd Mist.kit q14 q11 (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.spot_intro Mist.kit q14 8 q11 85 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 85 9)) (Tropic.spot_intro Mist.kit q14 9 q10 85 rfl rfl) q8
                      (Tropic.Pack.spot (Nat.pow 85 7)) (Tropic.spot_intro Mist.kit q14 7 q8 85 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
                    have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 5 q6 85 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro Mist.kit q14 7 q8 85 rfl rfl) rfl
                    have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q26
                    have q29 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit (Real.log M) (Real.log q12)) 85 rfl rfl
                    have q30 := Tropic.spot_intro Mist.kit q14 11 (Real.log q12) 85 rfl rfl
                    have q31 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q12)
                    have q32 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 12)) (Tropic.Pack.spot (Nat.pow 85 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 1))))
                      (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q16 q31)
                    have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 10 q13 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 9 q10 85 rfl rfl) _ _ q30 (Tropic.Op.subRow Mist.kit (Real.log q12) q10)
                    have q34 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 10)) (Tropic.Pack.spot (Nat.pow 85 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 11)))) q33
                    have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzTimes _ _ _ q32 8)
                    have q36 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q35)
                    have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                    have q38 := Tropic.Lin.ofGood Mist.kit q14 true q13 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 85 3)) q18 q37
                    let q45 : ℝ := Tropic.Op.sub Mist.kit M q12
                    have q48 := fun (q44 : Tropic.Good Mist.kit true true q45) => have q46 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q45) (Tropic.Op.leSub Mist.kit M q12) q44 :);
                      (@Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q12 M) hm q46 :)
                    have q50 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q12)) (Tropic.Op.leSub Mist.kit q2 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                    have q52 := fun (q49 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q2 q12 true q50 q49 (@And.left _ _ (@Model.rho_basic _ w P))
                    have q53 := Tropic.Step.inv_good Mist.kit q3 q4 (@Eq.refl ℝ q4) false false
                    have q54 := Tropic.Step.inv_good Mist.kit q3 q4 (@Eq.refl ℝ q4) true false
                    have q55 := Iff.mpr q54 (Tropic.Step.pow_even Mist.kit M q3 4 rfl)
                    have q58 := fun (q43 : Tropic.Good Mist.kit true true q4) => have q56 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q3 7 rfl) (Iff.mp q53
                      (Tropic.Step.sign_zero _ _ q55 q43)) :); (Mist.Rule.bridge_pn M q12 false q48 (Classical.byContradiction q52) (Tropic.Step.of_zero Mist.kit M true q56) :)
                    have q70 := fun (q67 : Tropic.Good Mist.kit false false q7) => have q68 := (@Iff.mp (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q7 15 rfl) q67 :);
                      (Mist.Rule.bridge_pn M q12 false q48 (Classical.byContradiction q52) (Tropic.Step.of_zero Mist.kit M true q68) :)
                    have q74 := Tropic.Step.of_zero Mist.kit (Real.log q12) false Real.log_one
                    have q75 := Tropic.Lin.ofGood Mist.kit q14 true q13 false (Real.log q12) (Tropic.Pack.spot (Nat.pow 85 11)) q30 q74
                    have q76 := Tropic.Lin.times Mist.kit q14 true q13 (Tropic.Pack.spot (Nat.pow 85 11)) q75 7
                    have q80 := fun (q77 : ¬Tropic.Good Mist.kit true false q45) => have q78 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q45) (Tropic.Op.leSub Mist.kit M q12) (Tropic.Step.sign_cover _ _ q77) :);
                      (@Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q12 M) hm q78 :)
                    let q82 : ℝ := Tropic.Op.sub Mist.kit q12 q9
                    have q85 := fun (q81 : Tropic.Good Mist.kit true true q82) => have q83 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q82) (Tropic.Op.leSub Mist.kit q12 q9) q81 :);
                      (@Iff.mp (q2 * M ^ 16 < 1 :) _ (Tropic.Op.ltNot Mist.kit q9 q12) hp q83 :)
                    have q86 := Tropic.Step.prod_sign Mist.kit q2 q7 q9 rfl false false (@And.left _ _ (@Model.rho_basic _ w P)) (Tropic.Step.pow_even Mist.kit M q7 8 rfl)
                    have q87 := Mist.Rule.bridge_l M q12 false (Classical.byContradiction q80) (Mist.Rule.bridge_pn q12 q9 false q85 q86)
                    have q88 := Tropic.Lin.ofGood Mist.kit q14 true q13 false (Tropic.Op.sub Mist.kit (Real.log M) (Real.log q12)) (Tropic.Pack.spot (Nat.pow 85 12)) q29 q87
                    have q89 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 12)) q88 8
                    have q90 := Tropic.Lin.plus Mist.kit q14 true q13 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 85 11)) 7) q76 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 85 12)) 8) q89
                    have q96 := fun (q1 : (¬q2 < (M ^ 8)⁻¹ :)) => have q41 := (fun (q39 : ¬Tropic.Op.le Mist.kit q4 q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 q4) q39) :); have q42 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                      (Tropic.Op.sub Mist.kit q4 q2)) (Tropic.Op.leSub Mist.kit q4 q2) (Classical.byContradiction q41) :); have q59 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q23 (Mist.Rule.bridge_lr q4 q2 false q42 q58) :);
                      have q60 := (Tropic.Lin.plus Mist.kit q14 true q13 (Tropic.Pack.spot (Nat.pow 85 3)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 4))) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _
                      (Tropic.Lin.ofZero _ _ true q13 _ q36) _ q60 :); have q66 := (fun (q62 : Tropic.Good Mist.kit false false q2) => have q63 := (Mist.Rule.bridge_nn q4 q2 true q42 (Tropic.Step.of_zero Mist.kit q2 true q62) :);
                      have q64 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q3 7 rfl) (Iff.mp q53 (Tropic.Step.sign_zero _ _ q55 q63)) :);
                      (Mist.Rule.bridge_pn M q12 false q48 (Classical.byContradiction q52) (Tropic.Step.of_zero Mist.kit M true q64) :) :); have q71 := (Tropic.Step.prod_nz Mist.kit q2 q7 q9 (@Eq.refl ℝ q9) q66 q70 :);
                      have q72 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q14 8 q11 85 rfl rfl) q72 :);
                      have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 8))) q73 _ q90 :); have q94 := (fun (q92 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q2 q7 q9
                      (@Eq.refl ℝ q9) q66 q70 (Tropic.Step.sign_zero _ _ q86 q92) :); (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 85 10)) (@Tropic.spot_intro _ _ 10 _ 85 rfl rfl) (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                         (Nat.pow 85 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 85 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                         (Nat.pow 85 2)) (Tropic.Pack.spot (Nat.pow 85 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 4)) (Tropic.Pack.spot (Nat.pow 85 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2))))
                                                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 85 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                         (Nat.pow 85 1)) 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5))
                                                                                         (Tropic.Pack.spot (Nat.pow 85 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                         (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 10)) (Tropic.Pack.spot (Nat.pow 85 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 85 11))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 12)) (Tropic.Pack.spot
                                                                                         (Nat.pow 85 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 1))))) 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 3)) (Tropic.Pack.swap
                                                                                         (Tropic.Pack.spot (Nat.pow 85 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 8))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                         (Tropic.Pack.spot (Nat.pow 85 11)) 7) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 85 12)) 8)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q91) 0
                                                                                         (@Tropic.checked _ q14 _ 85 rfl rfl) (Mist.Rule.bridge_s q12 q9 false q85 q94) :)
                    exact Classical.byContradiction q96)
  apply D.maximum (fun X hx => H.regular (hq X hx).clear (H.column_fits _)) hD
  have hr : (M ^ 9)⁻¹ < D.r := by change _ < (M ^ 8)⁻¹; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : ℝ := Tropic.Op.pow Mist.kit M 9
                                                         let q3 : ℝ := Tropic.Op.inv Mist.kit q2
                                                         let q4 := Real.log q3
                                                         let q5 : ℝ := Tropic.Op.pow Mist.kit M 8
                                                         let q6 : ℝ := Tropic.Op.inv Mist.kit q5
                                                         let q7 : ℝ := Tropic.Step.one Mist.kit
                                                         let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log M) (Real.log q7)
                                                         let q9 : (Tropic.Basis Mist.kit) := { base := 35, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log M)
                                                                                                 (Tropic.fork Mist.kit 2 (fun h => q4) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                           Real.log q5) fun h => Real.log q6) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) q4) (Tropic.fork Mist.kit 7 (fun h => q8) fun h => Real.log q7))) }
                                                         have q10 := Tropic.spot_intro Mist.kit q9 0 (Real.log q2) 35 rfl rfl
                                                         have q11 := Tropic.spot_intro Mist.kit q9 3 (Tropic.Step.zero Mist.kit) 35 rfl rfl
                                                         have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 2 q4 35 rfl rfl) _ _ q10 _ _ q11 (Mist.Rule.log_inv q2)
                                                         have q13 := Tropic.spot_intro Mist.kit q9 4 (Real.log q5) 35 rfl rfl
                                                         have q14 := Tropic.spot_intro Mist.kit q9 1 (Real.log M) 35 rfl rfl
                                                         have q15 := Tropic.Lin.rscale Mist.kit q9 (Real.log q5) (Tropic.Pack.spot (Nat.pow 35 4)) q13 (Real.log M) (Tropic.Pack.spot (Nat.pow 35 1)) q14 1 8 (Mist.Rule.log_pow M 8)
                                                         have q16 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 35 1)) 8))) q15
                                                         have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q16
                                                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 35 rfl rfl) 1 9 (@Mist.Rule.log_pow M 9)) _ q17
                                                         have q19 := Tropic.spot_intro Mist.kit q9 5 (Real.log q6) 35 rfl rfl
                                                         have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q13 _ _ q11 (Mist.Rule.log_inv q5)
                                                         have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 6 _ 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 2 q4 35 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit (Real.log q6) q4)
                                                         have q22 := Tropic.spot_intro Mist.kit q9 8 (Real.log q7) 35 rfl rfl
                                                         have q23 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q7)
                                                         have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 7 q8 35 rfl rfl) _ _ q22 _ _ q14 q23
                                                         have q25 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 35 1)))) q24
                                                         have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q25)
                                                         have q27 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q26)
                                                         let q34 : ℝ := Tropic.Op.sub Mist.kit M q7
                                                         have q37 := fun (q33 : ¬Tropic.Good Mist.kit true false q34) => have q35 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q34) (Tropic.Op.leSub Mist.kit M q7)
                                                           (Tropic.Step.sign_cover _ _ q33) :); (@Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q7 M) hm q35 :)
                                                         have q38 := Tropic.Step.inv_good Mist.kit q2 q3 (@Eq.refl ℝ q3) true true
                                                         have q39 := Tropic.Step.inv_good Mist.kit q2 q3 (@Eq.refl ℝ q3) false false
                                                         have q40 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) false false
                                                         have q41 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true false
                                                         have q42 := Iff.mpr q41 (Tropic.Step.pow_even Mist.kit M q5 4 rfl)
                                                         have q48 := fun (q32 : Tropic.Good Mist.kit true true q6) => have q43 := (@Iff.mp (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false M)
                                                           (Tropic.Step.pow_zero_link Mist.kit M q5 7 rfl) (Iff.mp q40 (Tropic.Step.sign_zero _ _ q42 q32)) :); have q44 := (@Iff.mpr (Tropic.Good Mist.kit false false q2)
                                                           (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q2 8 rfl) q43 :); have q45 := (Tropic.Step.of_zero Mist.kit q3 true (Iff.mpr q39 q44) :);
                                                           have q46 := (Iff.mp (Tropic.Step.pow_odd Mist.kit M q2 4 rfl true) (Iff.mp q38 q45) :);
                                                           (Mist.Rule.bridge_np M q7 false (Classical.byContradiction q37) (Tropic.Step.pos_one Mist.kit) q46 :)
                                                         have q49 := Tropic.spot_intro Mist.kit q9 6 (Tropic.Op.sub Mist.kit (Real.log q6) q4) 35 rfl rfl
                                                         have q51 := Tropic.Step.of_zero Mist.kit (Real.log q7) false Real.log_one
                                                         have q52 := Tropic.Lin.ofGood Mist.kit q9 true q8 false (Real.log q7) (Tropic.Pack.spot (Nat.pow 35 8)) q22 q51
                                                         have q56 := fun (q54 : Tropic.Good Mist.kit true true q34) => @Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q7 M) hm (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit M q7) q54)
                                                         have q57 := Mist.Rule.bridge_s M q7 false q56 (Tropic.Step.pos_one Mist.kit)
                                                         have q59 := fun (q1 : (¬(M ^ 9)⁻¹ < (M ^ 8)⁻¹ :)) => have q30 := (fun (q28 : ¬Tropic.Op.le Mist.kit q6 q3) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q3 q6) q28) :);
                                                           have q31 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (Classical.byContradiction q30) :);
                                                           have q50 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q49 (Mist.Rule.bridge_lr q6 q3 false q31 q48) :); have q53 := (Tropic.Lin.plus Mist.kit q9 true q8 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 35 6))) q50 (Tropic.Pack.spot (Nat.pow 35 8)) q52 :);
                                                           (Tropic.Lin.finish Mist.kit q9 true q8 true (Tropic.Pack.spot (Nat.pow 35 7)) (@Tropic.spot_intro _ _ 7 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 9))) (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 8))))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 35 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q53) 0
                                                              (@Tropic.checked _ q9 _ 35 rfl rfl) q57 :)
                                                         exact Classical.byContradiction q59)
  filter_upwards [D.near, D.far hr] with X hx hx'
  change _ < E.rho w (X-0) at hx'
  rw [sub_zero] at hx'
  have := (hq X hx).separated (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : ℝ := Tropic.Step.one Mist.kit
                                   have q3 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q2)
                                   let q4 : ℝ := Tropic.Op.pow Mist.kit M 2
                                   let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log M) (Real.log q2)
                                   let q6 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log M) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit
                                     (Real.log q4) (Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => q5)) }
                                   have q7 := Tropic.spot_intro Mist.kit q6 3 (Real.log q2) 17 rfl rfl
                                   have q8 := Tropic.spot_intro Mist.kit q6 1 (Real.log M) 17 rfl rfl
                                   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 4 q5 17 rfl rfl) _ _ q7 _ _ q8 q3
                                   have q10 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) 2
                                   have q11 := Tropic.spot_intro Mist.kit q6 0 (Real.log q4) 17 rfl rfl
                                   have q12 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q2)
                                   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 2 _ 17 rfl rfl) _ _ q7 _ _ q11 q12
                                   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) 1 2 (@Mist.Rule.log_pow M 2)) _
                                     (Tropic.Lin.rzPlus _ _ _ q13 _ q10)
                                   have q15 := Tropic.Step.of_zero Mist.kit (Real.log q2) false Real.log_one
                                   have q24 := fun (q21 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q2)) => have q22 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q2))
                                     (Tropic.Op.leSub Mist.kit M q2) q21 :); (@Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q2 M) hm q22 :)
                                   have q32 := Tropic.spot_intro Mist.kit q6 2 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) 17 rfl rfl
                                   have q42 := fun (q1 : (¬1 < M ^ 2 :)) => have q18 := (fun (q16 : ¬Tropic.Op.le Mist.kit q4 q2) => have q17 := (@Iff.mpr (1 < M ^ 2 :) _ (Tropic.Op.ltNot Mist.kit q2 q4) q16 :); (q1 q17 :) :);
                                     have q19 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2)) (Tropic.Op.leSub Mist.kit q4 q2) (Classical.byContradiction q18) :); have q27 := (fun
                                     (q25 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q4 q2 true q19 q25 (Tropic.Step.pow_even Mist.kit M q4 1 rfl) :); have q31 := (fun (q20 : Tropic.Good Mist.kit true true q4) =>
                                     have q28 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit M q4 1 rfl) q20 :); have q29 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M)
                                     (Tropic.Step.pow_zero_link Mist.kit M q4 1 rfl) q28 :); (Mist.Rule.bridge_pn M q2 false q24 (Classical.byContradiction q27) (Tropic.Step.of_zero Mist.kit M true q29) :) :);
                                     have q33 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q32 (Mist.Rule.bridge_lr q4 q2 false q19 q31) :); have q34 := (Tropic.Lin.plus Mist.kit q6 true q5 (Tropic.Pack.spot (Nat.pow 17 3))
                                     (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q14) _ q34 :);
                                     have q40 := (fun (q36 : Tropic.Good Mist.kit true true q2) => have q37 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit M q4 1 rfl) (Mist.Rule.bridge_nn q4 q2 true q19 q36) :);
                                     have q38 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M) (Tropic.Step.pow_zero_link Mist.kit M q4 1 rfl) q37 :); (Mist.Rule.bridge_pn M q2 false q24
                                     (Classical.byContradiction q27) (Tropic.Step.of_zero Mist.kit M true q38) :) :);
                                     (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro _ _ 4 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 17 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                                        (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                                        (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 17 2))))) q35 1 (@Tropic.checked _ q6 _ 17 rfl rfl) (Mist.Rule.bridge_s M q2 false q24 q40) :)
                                   exact Classical.byContradiction q42)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 := Model.rho E.toModel w X
                                                                              let q3 := q2 * (M ^ 2) ^ 16
                                                                              let q4 : ℝ := Tropic.Op.pow Mist.kit M 2
                                                                              let q5 : ℝ := Tropic.Op.pow Mist.kit q4 16
                                                                              let q6 := Real.log q2
                                                                              let q7 : ℝ := Tropic.Op.add Mist.kit q6 (Real.log q5)
                                                                              let q8 : ℝ := Tropic.Op.mul Mist.kit q2 q5
                                                                              let q9 := Real.log q8
                                                                              let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
                                                                              let q11 : ℝ := Tropic.Step.one Mist.kit
                                                                              let q12 : ℝ := Tropic.Op.sub Mist.kit (Real.log q11) q9
                                                                              let q13 : ℝ := Tropic.Op.pow Mist.kit M 9
                                                                              let q14 : ℝ := Tropic.Op.inv Mist.kit q13
                                                                              let q15 := Real.log q14
                                                                              let q16 : (Tropic.Basis Mist.kit) := { base := 209, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4)
                                                                                                                       (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Real.log q5)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                                       (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 5 (fun h => q10) fun h => q9))) (Tropic.fork Mist.kit 9
                                                                                (Tropic.fork Mist.kit 7 (fun h => q12) (Tropic.fork Mist.kit 8 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log M) (Real.log q11)))
                                                                                (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q13) fun h => q15) (Tropic.fork Mist.kit 12 (fun h => Tropic.Step.zero Mist.kit) fun h =>
                                                                                Tropic.Op.sub Mist.kit q6 q15))) }
                                                                              have q17 := Tropic.spot_intro Mist.kit q16 0 (Real.log q4) 209 rfl rfl
                                                                              have q18 := Tropic.spot_intro Mist.kit q16 1 (Real.log M) 209 rfl rfl
                                                                              have q19 := Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ (Mist.Rule.log_pow M 2)
                                                                              have q20 := Tropic.spot_intro Mist.kit q16 2 (Real.log q5) 209 rfl rfl
                                                                              have q21 := Tropic.Lin.rscale _ _ _ _ q20 _ _ q17 _ _ (Mist.Rule.log_pow q4 16)
                                                                              have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q19 16) _ q21
                                                                              have q23 := Tropic.Lin.radd Mist.kit q16 q10 (Tropic.Pack.spot (Nat.pow 209 5)) (Tropic.spot_intro Mist.kit q16 5 q10 209 rfl rfl) q9 (Tropic.Pack.spot
                                                                                (Nat.pow 209 6)) (Tropic.spot_intro Mist.kit q16 6 q9 209 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 209 4)) (Tropic.spot_intro Mist.kit q16 4 q7 209 rfl rfl)
                                                                                (Tropic.Op.subRow Mist.kit q7 q9)
                                                                              have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 3 q6 209 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q16 4 q7 209 rfl rfl)
                                                                                (@Eq.refl ℝ q7)
                                                                              have q25 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 3)) (Tropic.Pack.spot (Nat.pow 209 2)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 4)))) q24
                                                                              have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q23)
                                                                              have q27 := Tropic.spot_intro Mist.kit q16 9 (Tropic.Op.sub Mist.kit (Real.log M) (Real.log q11)) 209 rfl rfl
                                                                              have q28 := Tropic.spot_intro Mist.kit q16 8 (Real.log q11) 209 rfl rfl
                                                                              have q29 := Tropic.Op.subRow Mist.kit (Real.log M) (Real.log q11)
                                                                              have q30 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 9)) (Tropic.Pack.spot (Nat.pow 209 8)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 1)))) (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q18 q29)
                                                                              have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 7 q12 209 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 6 q9 209 rfl rfl) _ _ q28
                                                                                (Tropic.Op.subRow Mist.kit (Real.log q11) q9)
                                                                              have q32 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 7)) (Tropic.Pack.spot (Nat.pow 209 6)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 8)))) q31
                                                                              have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzTimes _ _ _ q30 23)
                                                                              have q34 := Tropic.spot_intro Mist.kit q16 11 q15 209 rfl rfl
                                                                              have q35 := Tropic.spot_intro Mist.kit q16 10 (Real.log q13) 209 rfl rfl
                                                                              have q36 := Tropic.spot_intro Mist.kit q16 12 (Tropic.Step.zero Mist.kit) 209 rfl rfl
                                                                              have q37 := Tropic.Lin.radd Mist.kit q16 q15 (Tropic.Pack.spot (Nat.pow 209 11)) q34 (Real.log q13) (Tropic.Pack.spot (Nat.pow 209 10)) q35
                                                                                (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 209 12)) q36 (Mist.Rule.log_inv q13)
                                                                              have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 13 _ 209 rfl rfl) _ _ q34 _ _ (Tropic.spot_intro Mist.kit q16 3 q6 209 rfl rfl)
                                                                                (Tropic.Op.subRow Mist.kit q6 q15)
                                                                              have q39 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzNeg _ _ _ q38)
                                                                              have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.rscale _ q16 _ _ (@Tropic.spot_intro _ q16 10 _ 209 rfl rfl) _ _ q18 1 9
                                                                                (@Mist.Rule.log_pow M 9))) _ q39
                                                                              have q41 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q40)
                                                                              have q42 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                                              let q45 : ℝ := Tropic.Op.sub Mist.kit q2 q14
                                                                              have q47 := fun (q44 : ¬Tropic.Good Mist.kit true false q45) => have q46 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q45) (Tropic.Op.leSub Mist.kit q2 q14)
                                                                                (Tropic.Step.sign_cover _ _ q44) :); (Iff.mp (Tropic.Op.ltNot Mist.kit q14 q2) hx' q46 :)
                                                                              have q52 := fun (q49 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit M q11)) => have q50 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                                                (Tropic.Op.sub Mist.kit M q11)) (Tropic.Op.leSub Mist.kit M q11) q49 :); (@Iff.mp (1 < M) _ (Tropic.Op.ltNot Mist.kit q11 M) hm q50 :)
                                                                              have q54 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (@And.left _ _ (@And.right _ _
                                                                                (@Model.rho_basic _ w X)))
                                                                              have q56 := fun (q53 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q2 q11 true q54 q53 (@And.left _ _ (@Model.rho_basic _ w X))
                                                                              have q57 := Tropic.Step.inv_good Mist.kit q13 q14 (@Eq.refl ℝ q14) true true
                                                                              have q60 := fun (q48 : Tropic.Good Mist.kit true true q14) => have q58 := (Iff.mp (Tropic.Step.pow_odd Mist.kit M q13 4 rfl true) (Iff.mp q57 q48) :);
                                                                                (Mist.Rule.bridge_pn M q11 false q52 (Classical.byContradiction q56) q58 :)
                                                                              have q62 := fun (q43 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_np q2 q14 false (Classical.byContradiction q47) q60
                                                                                (Tropic.Step.of_zero Mist.kit q2 true q43)
                                                                              have q64 := Tropic.Step.inv_good Mist.kit q13 q14 (@Eq.refl ℝ q14) false false
                                                                              have q65 := Tropic.Step.pow_zero_link Mist.kit q4 q5 15 (@Eq.refl ℝ q5)
                                                                              have q72 := fun (q63 : Tropic.Good Mist.kit false false q5) => have q66 := (@Iff.mp (Tropic.Good Mist.kit false false q5)
                                                                                (Tropic.Good Mist.kit false false q4) q65 q63 :); have q67 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false M)
                                                                                (Tropic.Step.pow_zero_link Mist.kit M q4 1 rfl) q66 :); have q68 := (@Iff.mpr (Tropic.Good Mist.kit false false q13) (Tropic.Good Mist.kit false false M)
                                                                                (Tropic.Step.pow_zero_link Mist.kit M q13 8 rfl) q67 :); have q69 := (Tropic.Step.of_zero Mist.kit q14 true (Iff.mpr q64 q68) :); have q70 := (Iff.mp
                                                                                (Tropic.Step.pow_odd Mist.kit M q13 4 rfl true) (Iff.mp q57 q69) :); (Mist.Rule.bridge_pn M q11 false q52 (Classical.byContradiction q56) q70 :)
                                                                              have q73 := Tropic.Step.prod_nz Mist.kit q2 q5 q8 rfl q62 q72
                                                                              have q74 := Tropic.Step.of_zero Mist.kit q10 true (Mist.Rule.log_mul _ _ _ rfl q73)
                                                                              have q75 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q16 5 q10 209 rfl rfl) q74
                                                                              have q76 := Tropic.Lin.plus Mist.kit q16 true q12 (Tropic.Pack.spot (Nat.pow 209 12)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q36 q42) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 209 5))) q75
                                                                              have q77 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q41) _ q76
                                                                              have q78 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                                                                              have q79 := Tropic.Lin.ofGood Mist.kit q16 true q12 false (Real.log q11) (Tropic.Pack.spot (Nat.pow 209 8)) q28 q78
                                                                              have q80 := Tropic.Lin.times Mist.kit q16 true q12 (Tropic.Pack.spot (Nat.pow 209 8)) q79 22
                                                                              have q84 := fun (q82 : Tropic.Good Mist.kit true true q11) => Mist.Rule.bridge_np q2 q14 false (Classical.byContradiction q47) q60
                                                                                (Mist.Rule.bridge_nn q2 q11 true q54 q82)
                                                                              have q86 := fun (q81 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Real.log M) (Real.log q11))) => Mist.Rule.bridge_s _ _ false q52 q84
                                                                                (Tropic.Step.sign_cover _ _ q81)
                                                                              have q87 := Tropic.Lin.ofGood Mist.kit q16 true q12 false (Tropic.Op.sub Mist.kit (Real.log M) (Real.log q11)) (Tropic.Pack.spot (Nat.pow 209 9)) q27
                                                                                (Classical.byContradiction q86)
                                                                              have q88 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 209 9)) q87 23
                                                                              have q89 := Mist.Rule.bridge_l q2 q14 false (Classical.byContradiction q47) q60
                                                                              have q90 := Tropic.spot_intro Mist.kit q16 13 (Tropic.Op.sub Mist.kit q6 q15) 209 rfl rfl
                                                                              have q91 := Tropic.Lin.plus _ _ _ _ _ q88 (Tropic.Pack.spot (Nat.pow 209 13)) (Tropic.Lin.ofGood _ _ true q12 false _ _ q90 q89)
                                                                              have q92 := Tropic.Lin.plus Mist.kit q16 true q12 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 8)) 22) q80 (Tropic.Pack.plus (Tropic.Pack.times
                                                                                (Tropic.Pack.spot (Nat.pow 209 9)) 23) (Tropic.Pack.spot (Nat.pow 209 13))) q91
                                                                              let q94 : ℝ := Tropic.Op.sub Mist.kit q11 q8
                                                                              have q98 := Tropic.Step.prod_sign Mist.kit q2 q5 q8 rfl false false (@And.left _ _ (@Model.rho_basic _ w X)) (Tropic.Step.pow_even Mist.kit q4 q5 8 rfl)
                                                                              have q100 := fun (q97 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q2 q5 q8 rfl q62 q72 (Tropic.Step.sign_zero _ _ q98 q97)
                                                                              have q102 := fun (q1 : ¬1 ≤ q3) => have q96 := (fun (q93 : Tropic.Good Mist.kit true true q94) => have q95 := (@Iff.mpr (1 ≤ q3)
                                                                                (Tropic.Good Mist.kit true true q94) (Tropic.Op.leSub Mist.kit q11 q8) q93 :); (q1 q95 :) :);
                                                                                (Tropic.Lin.finish Mist.kit q16 true q12 true (Tropic.Pack.spot (Nat.pow 209 7)) (@Tropic.spot_intro _ _ 7 _ 209 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 0)) 1)
                                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 1)) 2))) 16) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 2)) 1)
                                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 0)) 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 209 3)) (Tropic.Pack.spot (Nat.pow 209 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 4))))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 5)) (Tropic.Pack.spot (Nat.pow 209 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 4))))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 7)) (Tropic.Pack.spot
                                                                                   (Nat.pow 209 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 8))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 209 9)) (Tropic.Pack.spot (Nat.pow 209 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 1))))) 23)) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                   (Nat.pow 209 1)) 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 11)) (Tropic.Pack.spot (Nat.pow 209 10)))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 13))
                                                                                   (Tropic.Pack.spot (Nat.pow 209 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 3))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 209 12))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 209 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 8)) 22) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 209 9)) 23) (Tropic.Pack.spot (Nat.pow 209 13))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q92) 0
                                                                                   (@Tropic.checked _ q16 _ 209 rfl rfl) (Mist.Rule.bridge_s q11 q8 false q96 q100) :)
                                                                              exact Classical.byContradiction q102)) n
  rwa [pow_right_comm M, ← pow_mul] at this

open Topology in
lemma value (h : H.Budget w P M) (i : Coord d j) :
    w.v ((H.column i).eval P) ≤ (M ^ j) ^ 300 := by
  have ht : Tendsto (fun x : ℝ => (x ^ j) ^ 300) (𝓝[>] M) (𝓝 ((M ^ j) ^ 300)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow _).pow _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  change M < x at hx
  have hb := ((h.grid (-i.1)).mono hx.le).zero_column (h.one.trans_lt hx) i.2
  simpa [← H.column_translate i] using hb

lemma column (h : H.Budget w P M) (i : Coord d j) :
    h.disk.Holds (H.column i) ((M ^ j) ^ 600) := by
  refine ⟨fun hq => H.regular (h.of_mem hq).clear (H.column_fits i), ?_⟩
  intro Q hq
  have := (h.of_mem hq).value i
  rwa [pow_right_comm M, ← pow_mul] at this

end Budget
end OAI.NumberTheory.ShaFiniteness.Jets.Packet
