-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.Disk
public import OAI.NumberTheory.RankCircuits.EC.Quadratic
public import OAI.NumberTheory.RankCircuits.EC.Addition

/-!
# Local fields of the metric
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

lemma World.v_eps (w : World) {l} (hl : pr l = 0) : w.v (eps l) = 1 :=
  w.v_of_pow (by decide) (eps_sq hl)

namespace Model

variable (E : Model) (w : World)

lemma v_sigma_congr {z z'} (h : pr z = pr z') : w.v (E.T.sigma z) = w.v (E.T.sigma z') := by
  have h' : pr (z-z') = 0 := by rw [map_sub,h,sub_self]
  nth_rw 1 [←sub_add_cancel z z']
  rw [E.T.sigma_period h',map_mul,mult,map_mul,w.v_eps h',w.v_phase,one_mul,one_mul]

def ExactAt : World → Pt → Prop
  | .inf _, _ => False
  | @World.fin p e, P => E.Good p ∨ E.rho (.fin e) P < 1

structure MetricAt (C : ℝ) (q d : Pt → ℝ) : Prop where
  scale : 1 ≤ C
  quadratic : Quadratic q
  metric : ∀ z, w.v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z))
  lower : ∀ P, E.rho w P ≤ C * d P
  upper : ∀ P, d P ≤ C * E.rho w P
  x : ∀ P, P ≠ 0 → d P ^ 2 * max 1 (w.v (E.T.x P)) ∈ Set.Icc (1/C) C
  exact : ∀ P, E.ExactAt w P → d P = E.rho w P

lemma MetricAt.mono {E : Model} {w} {C C'} {q d}
    (m : E.MetricAt w C q d) (h : C ≤ C') :
    E.MetricAt w C' q d :=
  {m with
    scale := m.scale.trans h
    lower := fun P ↦ by (set_option backward.isDefEq.respectTransparency false in
                         let qq2 := rho E w P
                         let qq4 : ℝ := Tropic.Op.mul Mist.kit C' (d P)
                         let qq9 : ℝ := Tropic.Step.one Mist.kit
                         have qq10 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq9 C)) (Tropic.Op.leSub Mist.kit qq9 C) (scale m)
                         have qq12 := fun (qq8 : Tropic.Good Mist.kit false false C) => have qq11 := (Mist.Rule.bridge_nn qq9 C true qq10 (Tropic.Step.of_zero Mist.kit C true qq8) :); (Tropic.Step.pos_one _ qq11 :)
                         let qq14 : ℝ := Tropic.Op.mul Mist.kit C (d P)
                         have qq15 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq14)) (Tropic.Op.leSub Mist.kit qq2 qq14) (lower m P)
                         have qq17 := fun (qq13 : ¬Tropic.Good Mist.kit true false qq14) => Mist.Rule.bridge_np qq2 qq14 true qq15 qq13 (And.left (rho_basic E w P))
                         have qq20 := @Iff.mp (qq2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq9)) (Tropic.Op.leSub Mist.kit qq2 qq9) (@And.left _ _ (@And.right _ _ (rho_basic E w P)))
                         have qq22 := fun (qq19 : ¬Tropic.Good Mist.kit true false qq9) => Mist.Rule.bridge_np qq2 qq9 true qq20 qq19 (And.left (rho_basic E w P))
                         have qq24 := fun (qq18 : ¬Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_np qq9 C true qq10 qq18 (Classical.byContradiction qq22)
                         have qq27 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit C C')) (Tropic.Op.leSub Mist.kit C C') h
                         have qq29 := fun (qq26 : ¬Tropic.Good Mist.kit true false C') => Mist.Rule.bridge_np C C' true qq27 qq26 (Classical.byContradiction qq24)
                         have qq32 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P))) (Real.log qq4)
                         let qq33 : ℝ := Tropic.Op.sub Mist.kit (Real.log qq2) (Real.log qq4)
                         have qq34 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P))) (Real.log qq4)) 27 rfl rfl
                         have qq35 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 4 (Real.log qq4) 27 rfl rfl
                         have qq36 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 2 (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P))) 27 rfl rfl
                         have qq37 := Tropic.Lin.radd _ _ _ _ qq34 _ _ qq35 _ _ qq36 qq32
                         have qq38 := Tropic.Op.subRow Mist.kit (Real.log qq2) (Real.log qq4)
                         have qq39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 qq33 27 rfl rfl) _ _ qq35 _ _ (@Tropic.spot_intro _ _ 6 _ 27 rfl rfl) qq38
                         have qq40 := Tropic.Lin.rzPlus _ _ _ qq37 _ (Tropic.Lin.rzNeg _ _ _ qq39)
                         have qq41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _
                           (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl)) _ qq40
                         have qq42 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)
                         have qq43 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) 27 rfl rfl
                         have qq44 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 11 (Real.log qq14) 27 rfl rfl
                         have qq45 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 9 (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) 27 rfl rfl
                         have qq46 := Tropic.Lin.radd _ _ _ _ qq43 _ _ qq44 _ _ qq45 qq42
                         have qq47 := Tropic.Op.subRow Mist.kit (Real.log qq2) (Real.log qq14)
                         have qq48 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 27 rfl rfl) _ _ qq44 _ _ (@Tropic.spot_intro _ _ 6 _ 27 rfl rfl) qq47
                         have qq49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq46) _ qq48
                         have qq50 := Tropic.Op.subRow Mist.kit (Real.log C) (Real.log C')
                         have qq51 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) 27 rfl rfl
                         have qq52 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 0 (Real.log C') 27 rfl rfl
                         have qq53 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 8 (Real.log C) 27 rfl rfl
                         have qq54 := Tropic.Lin.radd _ _ _ _ qq51 _ _ qq52 _ _ qq53 qq50
                         have qq55 := Tropic.Lin.radd _ _ _ _ qq53 _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ qq45 rfl
                         have qq56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq54 _ qq55) _ qq49
                         have qq57 := Tropic.Lin.ofZero _ _ true qq33 _ (Tropic.Lin.rzPlus _ _ _ qq41 _ qq56)
                         have qq61 := fun (qq58 : Tropic.Good Mist.kit false false C') => have qq59 := (Mist.Rule.bridge_nn C C' true qq27 (Tropic.Step.of_zero Mist.kit C' true qq58) :);
                           (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq9 C true qq10 qq59) :)
                         have qq71 := fun (qq69 : Tropic.Good Mist.kit true true C) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq9 C true qq10 qq69)
                         have qq72 := Tropic.Lin.ofGood _ _ true qq33 true _ _ qq51 (Mist.Rule.bridge_lr C C' false qq27 qq71)
                         have qq75 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h =>
                                                                      Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P)))
                                                                      (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h => qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2)
                           (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log
                           (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2)
                           (Real.log qq14)))) }) 12 (Tropic.Op.sub Mist.kit (Real.log qq2) (Real.log qq14)) 27 rfl rfl
                         have qq97 := fun (qq1 : ¬qq2 ≤ C' * d P) => have qq6 := (fun (qq3 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq4)) => have qq5 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                           (Tropic.Op.sub Mist.kit qq2 qq4)) (Tropic.Op.leSub Mist.kit qq2 qq4) qq3 :); (qq1 qq5 :) :); have qq88 := (fun (qq31 : ¬Tropic.Good Mist.kit true true qq2) => have qq65 := (fun
                           (qq62 : Tropic.Good Mist.kit false false (d P)) => have qq63 := (Tropic.Step.prod_sign _ _ _ qq14 rfl _ _ (Classical.byContradiction qq24) (Tropic.Step.of_zero Mist.kit (d P) true qq62) :); (qq31
                           (Mist.Rule.bridge_nn qq2 qq14 true qq15 qq63) :) :); have qq66 := (Tropic.Step.prod_nz Mist.kit C' (d P) qq4 rfl qq61 qq65 :); have qq67 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                           (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P))) (Real.log qq4)) true (Mist.Rule.log_mul _ _ _ rfl qq66) :); have qq68 := (Tropic.Lin.plus _ _ _ _ _ qq57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))
                           (Tropic.Lin.ofGood _ _ _ qq33 _ _ _ qq34 qq67) :); have qq73 := (Tropic.Step.prod_nz Mist.kit C (d P) qq14 rfl qq12 qq65 :); have qq74 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                           (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) (Real.log qq14)) false (Mist.Rule.log_mul _ _ _ rfl qq73) :); have qq76 := (Tropic.Lin.ofGood _ _ true qq33 true _ _ qq75
                           (Mist.Rule.bridge_lr qq2 qq14 false qq15 qq31) :); have qq77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Lin.ofGood _ _ _ qq33 _ _ _ qq43 qq74) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 27 12))) qq76 :); have qq78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) qq72 _ qq77 :); have qq83 := (fun (qq80 : ¬Tropic.Good Mist.kit true false (d P)) =>
                           have qq81 := (Tropic.Step.prod_sign _ _ (d P) qq14 rfl _ true (Classical.byContradiction qq24) (Tropic.Step.sign_cover _ _ qq80) :); (qq31 (Mist.Rule.bridge_nn qq2 qq14 true qq15 qq81) :) :);
                           have qq84 := (Tropic.Step.prod_sign _ _ _ qq4 rfl _ _ (Classical.byContradiction qq29) (Classical.byContradiction qq83) :); have qq86 := (fun (qq79 : Tropic.Good Mist.kit true true qq4) =>
                           Tropic.Step.prod_nz Mist.kit C' (d P) qq4 rfl qq61 qq65 (Tropic.Step.sign_zero _ _ qq84 qq79) :); (Tropic.Lin.finish Mist.kit
                           ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log (d P)) fun h => Tropic.Op.add Mist.kit (Real.log C')
                                (Real.log (d P)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log (d P))) (Real.log qq4)) (Tropic.fork Mist.kit 4 (fun h => Real.log qq4) fun h =>
                                qq33))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log qq2) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h => Real.log C))
                           (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log (d P)))
                           (Real.log qq14)) (Tropic.fork Mist.kit 11 (fun h => Real.log qq14) fun h => Tropic.Op.sub Mist.kit (Real.log qq2) (Real.log qq14)))) }) true qq33 true (Tropic.Pack.spot (Nat.pow 27 5))
                           (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                           (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ qq68 _ qq78) 0
                           (@Tropic.checked _ _ _ 27 rfl rfl) (Mist.Rule.bridge_s qq2 qq4 false qq6 qq86) :) :); have qq90 := (fun (qq25 : Tropic.Good Mist.kit true false (d P)) => have qq30 := (Tropic.Step.prod_sign _ _ _ qq4 rfl _ _
                           (Classical.byContradiction qq29) qq25 :); (Mist.Rule.bridge_pn qq2 qq4 false qq6 qq30 (Classical.byContradiction qq88) :) :); have qq91 := (Tropic.Step.prod_sign _ _ (d P) qq14 rfl _ true
                           (Classical.byContradiction qq24) (Tropic.Step.sign_cover _ _ qq90) :); have qq92 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq17) qq91 :); have qq94 := (fun (qq7 : ¬Tropic.Good Mist.kit false false
                           (d P)) => Tropic.Step.prod_nz Mist.kit C (d P) qq14 rfl qq12 qq7 qq92 :); have qq95 := (Tropic.Step.prod_right Mist.kit C' (d P) qq4 rfl (Classical.byContradiction qq94) :);
                           (Mist.Rule.bridge_pn qq2 qq4 false qq6 (Tropic.Step.of_zero Mist.kit qq4 false qq95) (Classical.byContradiction qq88) :)
                         exact Classical.byContradiction qq97)
    upper := fun P ↦ by (set_option backward.isDefEq.respectTransparency false in
                         let qq2 := rho E w P
                         let qq3 : ℝ := Tropic.Op.mul Mist.kit C' qq2
                         have qq4 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log qq2)) (Real.log qq3)
                         let qq5 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C') (Real.log qq2)) (Real.log qq3)
                         let qq6 : ℝ := Tropic.Op.sub Mist.kit (Real.log (d P)) (Real.log qq3)
                         let qq7 : ℝ := Tropic.Op.mul Mist.kit C qq2
                         let qq8 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log qq2)) (Real.log qq7)
                         let qq9 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log C') (Tropic.fork Mist.kit 1 (fun h => Real.log qq2) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log C') (Real.log qq2))) (Tropic.fork Mist.kit 3 (fun h => qq5) (Tropic.fork Mist.kit 4 (fun h => Real.log qq3) fun h => qq6)))
                                                                  (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (d P)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) fun h =>
                           Real.log C)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log C) (Real.log qq2)) fun h => qq8) (Tropic.fork Mist.kit 11 (fun h => Real.log qq7) fun h =>
                           Tropic.Op.sub Mist.kit (Real.log (d P)) (Real.log qq7)))) }
                         have qq10 := Tropic.spot_intro Mist.kit qq9 4 (Real.log qq3) 27 rfl rfl
                         have qq11 := Tropic.spot_intro Mist.kit qq9 2 (Tropic.Op.add Mist.kit (Real.log C') (Real.log qq2)) 27 rfl rfl
                         have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq9 3 qq5 27 rfl rfl) _ _ qq10 _ _ qq11 qq4
                         have qq13 := Tropic.spot_intro Mist.kit qq9 6 (Real.log (d P)) 27 rfl rfl
                         have qq14 := Tropic.Op.subRow Mist.kit (Real.log (d P)) (Real.log qq3)
                         have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq9 5 qq6 27 rfl rfl) _ _ qq10 _ _ qq13 qq14
                         have qq16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq12) _ qq15
                         have qq17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl) _ qq16
                         have qq18 := Tropic.spot_intro Mist.kit qq9 7 (Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) 27 rfl rfl
                         have qq19 := Tropic.spot_intro Mist.kit qq9 0 (Real.log C') 27 rfl rfl
                         have qq20 := Tropic.spot_intro Mist.kit qq9 8 (Real.log C) 27 rfl rfl
                         have qq21 := Tropic.Op.subRow Mist.kit (Real.log C) (Real.log C')
                         have qq22 := Tropic.Lin.radd _ _ _ _ qq18 _ _ qq19 _ _ qq20 qq21
                         have qq23 := Tropic.spot_intro Mist.kit qq9 1 (Real.log qq2) 27 rfl rfl
                         have qq24 := Tropic.spot_intro Mist.kit qq9 9 (Tropic.Op.add Mist.kit (Real.log C) (Real.log qq2)) 27 rfl rfl
                         have qq25 := Tropic.Lin.radd _ _ _ _ qq20 _ _ qq23 _ _ qq24 rfl
                         have qq26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq22) _ (Tropic.Lin.rzNeg _ _ _ qq25)
                         have qq27 := Tropic.spot_intro Mist.kit qq9 11 (Real.log qq7) 27 rfl rfl
                         have qq28 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log C) (Real.log qq2)) (Real.log qq7)
                         have qq29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq9 10 qq8 27 rfl rfl) _ _ qq27 _ _ qq24 qq28
                         have qq30 := Tropic.Op.subRow Mist.kit (Real.log (d P)) (Real.log qq7)
                         have qq31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq9 12 _ 27 rfl rfl) _ _ qq27 _ _ qq13 qq30
                         have qq32 := Tropic.Lin.rzPlus _ _ _ qq29 _ (Tropic.Lin.rzNeg _ _ _ qq31)
                         have qq33 := Tropic.Lin.rzPlus _ _ _ qq17 _ (Tropic.Lin.rzPlus _ _ _ qq26 _ qq32)
                         have qq40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ qq9 _ (@Tropic.Lin.rzNeg _ qq9 _ (@Tropic.Lin.radd _ qq9 _ _ qq19 _ _ qq23 _ _ qq11 rfl)) _ (@Tropic.Lin.rzPlus _ qq9 _ qq12 _
                           (@Tropic.Lin.rzNeg _ qq9 _ qq15))) _ (@Tropic.Lin.rzPlus _ qq9 _ (@Tropic.Lin.rzPlus _ qq9 _ qq22 _ qq25) _ (@Tropic.Lin.rzPlus _ qq9 _ (@Tropic.Lin.rzNeg _ qq9 _ qq29) _ qq31))
                         have qq42 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit C C')) (Tropic.Op.leSub Mist.kit C C') h
                         have qq45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (d P) qq7)) (Tropic.Op.leSub Mist.kit (d P) qq7) (upper m P)
                         have qq117 := fun (qq1 : ¬d P ≤ C' * qq2) => have qq37 := (fun (qq35 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (d P) qq3)) => have qq36 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                           (Tropic.Op.sub Mist.kit (d P) qq3)) (Tropic.Op.leSub Mist.kit (d P) qq3) qq35 :); (qq1 qq36 :) :); have qq85 := (fun (qq39 : ¬Tropic.Good Mist.kit true true (d P)) => have qq47 := (fun
                           (qq41 : Tropic.Good Mist.kit false false C') => have qq43 := (Mist.Rule.bridge_nn C C' true qq42 (Tropic.Step.of_zero Mist.kit C' true qq41) :);
                           have qq44 := (Tropic.Step.prod_sign Mist.kit C qq2 qq7 rfl true false qq43 (And.left (rho_basic E w P)) :); (qq39 (Mist.Rule.bridge_nn (d P) qq7 true qq45 qq44) :) :); have qq52 := (fun
                           (qq49 : ¬Tropic.Good Mist.kit true false C) => have qq50 := (Tropic.Step.prod_sign Mist.kit C qq2 qq7 rfl true false (Tropic.Step.sign_cover _ _ qq49) (And.left (rho_basic E w P)) :); (qq39 (Mist.Rule.bridge_nn
                           (d P) qq7 true qq45 qq50) :) :); have qq55 := (fun (qq48 : Tropic.Good Mist.kit false false qq2) => have qq53 := (Tropic.Step.prod_sign _ _ _ qq7 rfl _ _ (Classical.byContradiction qq52)
                           (Tropic.Step.of_zero Mist.kit qq2 true qq48) :); (qq39 (Mist.Rule.bridge_nn (d P) qq7 true qq45 qq53) :) :); have qq56 := (Tropic.Step.prod_nz Mist.kit C' qq2 qq3 rfl qq47 qq55 :);
                           have qq57 := (Tropic.Step.of_zero Mist.kit qq5 true (Mist.Rule.log_mul _ _ _ rfl qq56) :); have qq58 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro Mist.kit qq9 3 qq5 27 rfl rfl) qq57 :);
                           have qq59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) qq58 :); have qq63 := (fun (qq60 : Tropic.Good Mist.kit true true C) =>
                           have qq61 := (Tropic.Step.prod_sign Mist.kit C qq2 qq7 (@Eq.refl ℝ qq7) true false qq60 (And.left (rho_basic E w P)) :); (qq39 (Mist.Rule.bridge_nn (d P) qq7 true qq45 qq61) :) :);
                           have qq64 := (Tropic.Lin.ofGood _ _ true qq6 true _ _ qq18 (Mist.Rule.bridge_lr C C' false qq42 qq63) :); have qq68 := (fun (qq65 : Tropic.Good Mist.kit false false C) =>
                           have qq66 := (Tropic.Step.prod_sign Mist.kit C qq2 qq7 (@Eq.refl ℝ qq7) true false (Tropic.Step.of_zero Mist.kit C true qq65) (And.left (rho_basic E w P)) :); (qq39 (Mist.Rule.bridge_nn
                           (d P) qq7 true qq45 qq66) :) :); have qq69 := (Tropic.Step.prod_nz Mist.kit C qq2 qq7 rfl qq68 qq55 :); have qq70 := (Tropic.Step.of_zero Mist.kit qq8 false (Mist.Rule.log_mul _ _ _ rfl qq69) :);
                           have qq71 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro Mist.kit qq9 10 qq8 27 rfl rfl) qq70 :); have qq72 := (Tropic.Lin.ofGood _ _ true qq6 true _ _ (@Tropic.spot_intro _ qq9 12 _ 27 rfl rfl)
                           (Mist.Rule.bridge_lr (d P) qq7 false qq45 qq39) :); have qq73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) qq71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) qq72 :);
                           have qq74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) qq64 _ qq73 :); have qq80 := (fun (qq76 : ¬Tropic.Good Mist.kit true false C') =>
                           have qq77 := (Mist.Rule.bridge_nn C C' true qq42 (Tropic.Step.sign_cover _ _ qq76) :); have qq78 := (Tropic.Step.prod_sign Mist.kit C qq2 qq7 rfl true false qq77 (And.left (rho_basic E w P)) :); (qq39
                           (Mist.Rule.bridge_nn (d P) qq7 true qq45 qq78) :) :); have qq81 := (Tropic.Step.prod_sign Mist.kit C' qq2 qq3 (@Eq.refl ℝ qq3) false false (Classical.byContradiction qq80) (And.left (rho_basic E w P)) :);
                           have qq83 := (fun (qq75 : Tropic.Good Mist.kit true true qq3) => Tropic.Step.prod_nz Mist.kit C' qq2 qq3 rfl qq47 qq55 (Tropic.Step.sign_zero _ _ qq81 qq75) :); (Tropic.Lin.finish Mist.kit qq9 true qq6 true
                           (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro Mist.kit qq9 5 qq6 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                           (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 0)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))))
                           (Tropic.Lin.plus _ _ _ _ _ qq59 _ qq74) 0 (@Tropic.checked _ qq9 _ 27 rfl rfl) (Mist.Rule.bridge_s (d P) qq3 false qq37 qq83) :) :); have qq87 := (fun (qq34 : Tropic.Good Mist.kit false false C') =>
                           have qq38 := (Tropic.Step.prod_sign Mist.kit C' qq2 qq3 (@Eq.refl ℝ qq3) false false (Tropic.Step.of_zero Mist.kit C' false qq34) (And.left (rho_basic E w P)) :); (Mist.Rule.bridge_pn (d P) qq3 false qq37 qq38
                           (Classical.byContradiction qq85) :) :); have qq92 := (fun (qq89 : Tropic.Good Mist.kit true false C') => have qq90 := (Tropic.Step.prod_sign Mist.kit C' qq2 qq3 (@Eq.refl ℝ qq3) false false qq89 (And.left
                           (rho_basic E w P)) :); (Mist.Rule.bridge_pn (d P) qq3 false qq37 qq90 (Classical.byContradiction qq85) :) :); have qq95 := (fun (qq88 : Tropic.Good Mist.kit false false qq2) =>
                           have qq93 := (Tropic.Step.prod_sign _ C' _ qq3 rfl true _ (Tropic.Step.sign_cover _ _ qq92) (Tropic.Step.of_zero Mist.kit qq2 true qq88) :); (Mist.Rule.bridge_pn (d P) qq3 false qq37 qq93
                           (Classical.byContradiction qq85) :) :); have qq96 := (Tropic.Step.prod_nz Mist.kit C' qq2 qq3 rfl qq87 qq95 :); have qq97 := (Tropic.Step.of_zero Mist.kit qq5 false (Mist.Rule.log_mul _ _ _ rfl qq96) :);
                           have qq98 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro Mist.kit qq9 3 qq5 27 rfl rfl) qq97 :); have qq99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq33) (Tropic.Pack.spot
                           (Nat.pow 27 3)) qq98 :); have qq100 := (Tropic.Lin.ofGood _ _ true qq6 false _ _ qq18 (Mist.Rule.bridge_l C C' true qq42 qq92) :); have qq103 := (fun (qq101 : Tropic.Good Mist.kit false false C) =>
                           Mist.Rule.bridge_np C C' true qq42 qq92 (Tropic.Step.of_zero Mist.kit C false qq101) :); have qq104 := (Tropic.Step.prod_nz Mist.kit C qq2 qq7 rfl qq103 qq95 :);
                           have qq105 := (Tropic.Step.of_zero Mist.kit qq8 true (Mist.Rule.log_mul _ _ _ rfl qq104) :); have qq106 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro Mist.kit qq9 10 qq8 27 rfl rfl) qq105 :);
                           have qq108 := (Tropic.Step.sign_cover Mist.kit C (Mist.Rule.bridge_np C C' true qq42 qq92) :); have qq109 := (Tropic.Step.prod_sign Mist.kit C qq2 qq7 rfl true false qq108 (And.left (rho_basic E w P)) :);
                           have qq111 := (fun (qq107 : Tropic.Good Mist.kit true false qq7) => Tropic.Step.prod_nz Mist.kit C qq2 qq7 rfl qq103 qq95 (Tropic.Step.sign_zero _ _ qq107 qq109) :);
                           have qq112 := (Tropic.Lin.ofGood _ _ true qq6 false _ _ (@Tropic.spot_intro _ qq9 12 _ 27 rfl rfl) (Mist.Rule.bridge_l (d P) qq7 true qq45 qq111) :); have qq113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 27 10))) qq106 (Tropic.Pack.spot (Nat.pow 27 12)) qq112 :); have qq114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) qq100 _ qq113 :); have qq115 := (Mist.Rule.bridge_sr
                           (d P) qq3 true qq37 (Mist.Rule.bridge_np (d P) qq7 true qq45 qq111) :); (Tropic.Lin.finish Mist.kit qq9 true qq6 false (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                                                      (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
                                                                                                      (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.spot
                                                                                                      (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ qq99 _ qq114) 0 (@Tropic.checked _ qq9 _ 27 rfl rfl) qq115 :)
                         exact Classical.byContradiction qq117)
    x := fun P n ↦ by
      obtain ⟨l,u⟩ := m.x P n
      exact ⟨by (set_option backward.isDefEq.respectTransparency false in
                 let qq2 := DFunLike.coe (World.v w) (Theta.x E.T P)
                 let qq3 := d P ^ 2 * max 1 qq2
                 let qq4 : ℝ := Tropic.Step.one Mist.kit
                 let qq5 : ℝ := Tropic.Op.add Mist.kit (Real.log qq4) (Real.log (Tropic.Op.inv Mist.kit C'))
                 let qq6 : ℝ := Tropic.Op.div Mist.kit qq4 C'
                 let qq7 := Real.log qq6
                 let qq8 : ℝ := Tropic.Op.sub Mist.kit qq5 qq7
                 let qq9 : ℝ := Tropic.Op.sup Mist.kit qq4 qq2
                 let qq10 : ℝ := Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (d P) 2) qq9
                 let qq11 := Real.log qq10
                 let qq12 : ℝ := Tropic.Op.sub Mist.kit qq7 qq11
                 let qq13 : ℝ := Tropic.Op.inv Mist.kit C
                 let qq14 : ℝ := Tropic.Op.add Mist.kit (Real.log qq4) (Real.log qq13)
                 let qq15 : ℝ := Tropic.Op.div Mist.kit qq4 C
                 let qq16 := Real.log qq15
                 let qq17 : ℝ := Tropic.Op.sub Mist.kit qq14 qq16
                 let qq18 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.inv Mist.kit C')) fun h => Real.log C')
                                                           (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log qq4)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => qq5) fun h => qq8)
                                                           (Tropic.fork Mist.kit 6 (fun h => qq7) fun h => qq12))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => qq11) fun h => Real.log qq13)
                   (Tropic.fork Mist.kit 10 (fun h => Real.log C) fun h => qq14)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => qq17) fun h => qq16) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit qq16 qq11) fun h =>
                   Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')))) }
                 have qq19 := Tropic.spot_intro Mist.kit qq18 0 (Real.log (Tropic.Op.inv Mist.kit C')) 33 rfl rfl
                 have qq20 := Tropic.spot_intro Mist.kit qq18 1 (Real.log C') 33 rfl rfl
                 have qq21 := Tropic.spot_intro Mist.kit qq18 2 (Tropic.Step.zero Mist.kit) 33 rfl rfl
                 have qq22 := Tropic.Lin.radd _ _ _ _ qq19 _ _ qq20 _ _ qq21 (Mist.Rule.log_inv C')
                 have qq23 := Tropic.spot_intro Mist.kit qq18 3 (Real.log qq4) 33 rfl rfl
                 have qq24 := Tropic.Lin.radd _ _ _ _ qq23 _ _ qq19 _ _ (Tropic.spot_intro Mist.kit qq18 4 qq5 33 rfl rfl) rfl
                 have qq25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq22) _ qq24
                 have qq26 := Tropic.Lin.radd Mist.kit qq18 qq8 (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro Mist.kit qq18 5 qq8 33 rfl rfl) qq7 (Tropic.Pack.spot (Nat.pow 33 6))
                   (Tropic.spot_intro Mist.kit qq18 6 qq7 33 rfl rfl) qq5 (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro Mist.kit qq18 4 qq5 33 rfl rfl) (Tropic.Op.subRow Mist.kit qq5 qq7)
                 have qq27 := Tropic.Lin.rzNeg Mist.kit qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) qq26
                 have qq28 := Tropic.spot_intro Mist.kit qq18 7 qq12 33 rfl rfl
                 have qq29 := Tropic.spot_intro Mist.kit qq18 8 qq11 33 rfl rfl
                 have qq30 := Tropic.Lin.radd Mist.kit qq18 qq12 (Tropic.Pack.spot (Nat.pow 33 7)) qq28 qq11 (Tropic.Pack.spot (Nat.pow 33 8)) qq29 qq7 (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro Mist.kit qq18 6 qq7 33 rfl rfl)
                   (Tropic.Op.subRow Mist.kit qq7 qq11)
                 have qq31 := Tropic.Lin.rzNeg Mist.kit qq18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) qq30
                 have qq32 := Tropic.Lin.rzPlus _ _ _ qq25 _ (Tropic.Lin.rzPlus _ _ _ qq27 _ qq31)
                 have qq33 := Tropic.spot_intro Mist.kit qq18 9 (Real.log qq13) 33 rfl rfl
                 have qq34 := Tropic.spot_intro Mist.kit qq18 10 (Real.log C) 33 rfl rfl
                 have qq35 := Tropic.Lin.radd _ _ _ _ qq33 _ _ qq34 _ _ qq21 (Mist.Rule.log_inv C)
                 have qq36 := Tropic.Lin.rzPlus _ _ _ qq35 _ (@Tropic.Lin.rzNeg _ qq18 _ (@Tropic.Lin.radd _ qq18 _ _ qq23 _ _ qq33 qq14 _ (@Tropic.spot_intro _ qq18 11 qq14 33 rfl rfl) rfl))
                 have qq37 := Tropic.spot_intro Mist.kit qq18 12 qq17 33 rfl rfl
                 have qq38 := Tropic.spot_intro Mist.kit qq18 13 qq16 33 rfl rfl
                 have qq39 := Tropic.spot_intro Mist.kit qq18 11 qq14 33 rfl rfl
                 have qq40 := Tropic.Lin.radd Mist.kit qq18 qq17 (Tropic.Pack.spot (Nat.pow 33 12)) qq37 qq16 (Tropic.Pack.spot (Nat.pow 33 13)) qq38 qq14 (Tropic.Pack.spot (Nat.pow 33 11)) qq39 (Tropic.Op.subRow Mist.kit qq14 qq16)
                 have qq41 := Tropic.spot_intro Mist.kit qq18 15 (Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) 33 rfl rfl
                 have qq42 := Tropic.Op.subRow Mist.kit (Real.log C) (Real.log C')
                 have qq43 := Tropic.Lin.radd _ _ _ _ qq41 _ _ qq20 _ _ qq34 qq42
                 have qq44 := Tropic.spot_intro Mist.kit qq18 14 (Tropic.Op.sub Mist.kit qq16 qq11) 33 rfl rfl
                 have qq45 := Tropic.Lin.radd _ _ _ _ qq44 _ _ qq29 _ _ qq38 (Tropic.Op.subRow Mist.kit qq16 qq11)
                 have qq46 := Tropic.Lin.rzPlus _ _ _ qq40 _ (Tropic.Lin.rzPlus _ _ _ qq45 _ qq43)
                 have qq47 := Tropic.Lin.rzPlus _ _ _ qq32 _ (Tropic.Lin.rzPlus _ _ _ qq36 _ qq46)
                 let qq50 : ℝ := Tropic.Op.sub Mist.kit qq6 qq10
                 have qq53 := Tropic.Step.pow_even Mist.kit (d P) (Tropic.Op.pow Mist.kit (d P) 2) 1 rfl
                 have qq54 := Mist.Rule.bridge_nn qq9 qq2 false (Tropic.Op.maxY Mist.kit qq4 qq2) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                 have qq55 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ qq10) false false qq53 qq54
                 have qq66 := Tropic.Step.inv_good Mist.kit C qq13 rfl true true
                 have qq68 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq4 C)) (Tropic.Op.leSub Mist.kit qq4 C) (scale m)
                 have qq70 := fun (qq65 : Tropic.Good Mist.kit false false qq13) => have qq67 := (Iff.mp qq66 (Tropic.Step.of_zero Mist.kit qq13 true qq65) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq4 C true qq68 qq67) :)
                 have qq77 := fun (qq75 : ¬Tropic.Good Mist.kit true false qq4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq75)
                 have qq80 := fun (qq78 : ¬Tropic.Good Mist.kit true false qq13) => have qq79 := (Mist.Rule.bridge_nn qq4 C true qq68 (Iff.mp qq66 (Tropic.Step.sign_cover _ _ qq78)) :); (Tropic.Step.pos_one _ qq79 :)
                 have qq81 := Tropic.Step.prod_sign _ _ _ qq15 (Tropic.Op.divRow Mist.kit qq4 C) _ _ (Classical.byContradiction qq77) (Classical.byContradiction qq80)
                 have qq84 := @Iff.mp (1 / C ≤ qq3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq15 qq10)) (Tropic.Op.leSub Mist.kit qq15 qq10) l
                 have qq88 := fun (qq86 : Tropic.Good Mist.kit true true C) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq4 C true qq68 qq86)
                 have qq89 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit C C')) (Tropic.Op.leSub Mist.kit C C') h
                 have qq90 := Tropic.Lin.ofGood Mist.kit qq18 true qq12 true (Tropic.Op.sub Mist.kit (Real.log C) (Real.log C')) (Tropic.Pack.spot (Nat.pow 33 15)) qq41 (Mist.Rule.bridge_lr C C' false qq89 qq88)
                 have qq98 := fun (qq1 : ¬1 / C' ≤ qq3) => have qq52 := (fun (qq49 : Tropic.Good Mist.kit true true qq50) => have qq51 := (@Iff.mpr (1 / C' ≤ qq3) (Tropic.Good Mist.kit true true qq50)
                   (Tropic.Op.leSub Mist.kit qq6 qq10) qq49 :); (qq1 qq51 :) :); have qq57 := (fun (qq48 : Tropic.Good Mist.kit false false qq6) => Mist.Rule.bridge_pn qq6 qq10 false qq52 qq55
                   (Tropic.Step.of_zero Mist.kit qq6 true qq48) :); have qq58 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit qq4 C') qq57 :); have qq59 := (Tropic.Lin.ofGood _ _ _ qq12 _ _ _
                   (Tropic.spot_intro Mist.kit qq18 5 qq8 33 rfl rfl) (Tropic.Step.of_zero Mist.kit qq8 false qq58) :); have qq60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq47) (Tropic.Pack.spot
                   (Nat.pow 33 5)) qq59 :); have qq64 := (fun (qq61 : Tropic.Good Mist.kit false false qq4) => have qq62 := (Tropic.Step.prod_left Mist.kit qq4 (Tropic.Op.inv Mist.kit C') qq6 (Tropic.Op.divRow Mist.kit qq4 C') qq61 :);
                   (Mist.Rule.bridge_pn qq6 qq10 false qq52 qq55 (Tropic.Step.of_zero Mist.kit qq6 true qq62) :) :); have qq71 := (Tropic.Step.prod_nz Mist.kit qq4 qq13 qq15 (Tropic.Op.divRow Mist.kit qq4 C) qq64 qq70 :);
                   have qq72 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit qq4 C) qq71 :); have qq73 := (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq37 (Tropic.Step.of_zero Mist.kit qq17 true qq72) :); have qq83 := (fun
                   (qq74 : Tropic.Good Mist.kit true true qq15) => Tropic.Step.prod_nz Mist.kit qq4 qq13 qq15 (Tropic.Op.divRow Mist.kit qq4 C) qq64 qq70 (Tropic.Step.sign_zero _ _ qq81 qq74) :);
                   have qq85 := (Tropic.Lin.ofGood _ _ true qq12 true _ _ qq44 (Mist.Rule.bridge_lr qq15 qq10 false qq84 qq83) :); have qq91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) qq85
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) qq90 :); have qq92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) qq73 _ qq91 :); have qq96 := (fun
                   (qq93 : Tropic.Good Mist.kit true true qq10) => have qq94 := (Tropic.Step.sign_zero _ _ qq81 (Mist.Rule.bridge_nn qq15 qq10 true qq84 qq93) :); (Tropic.Step.prod_nz Mist.kit qq4 qq13 qq15
                   (Tropic.Op.divRow Mist.kit qq4 C) qq64 qq70 qq94 :) :); (Tropic.Lin.finish Mist.kit qq18 true qq12 true (Tropic.Pack.spot (Nat.pow 33 7)) (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                                                              (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                                              (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))
                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 33 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot
                                                                              (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot
                                                                              (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))))))) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 33 15)))))) (Tropic.Lin.plus _ _ _ _ _ qq60 _ qq92) 0 (@Tropic.checked _ qq18 _ 33 rfl rfl) (Mist.Rule.bridge_s qq6 qq10 false qq52 qq96) :)
                 exact Classical.byContradiction qq98), u.trans h⟩}

end Model
end OAI.NumberTheory.RankCircuits.EC
