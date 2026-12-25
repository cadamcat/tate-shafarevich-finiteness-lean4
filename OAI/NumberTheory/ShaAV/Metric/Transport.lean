-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Invariances of metrics

Weights are determined by their functional equation with bounded distortion;
in particular they depend only on the restriction of the absolute value
to a field of definition containing the point.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV

variable {g : AutC} {K : Amb} {w w' : World}

namespace PV

variable {X : PV}

lemma Stable.size_act (hg : X.Stable g) (w : World) (x : X) :
    X.size w (X.act g x) = X.size (wact w g) x :=
  w.sup_congr fun i => by rw [hg.coord_act, v_wact]

lemma Stable.chord_act (hg : X.Stable g) (w : World) (x y : X) :
    X.chord w (X.act g x) (X.act g y) = X.chord (wact w g) x y := by
  unfold chord
  rw [hg.size_act, hg.size_act]
  congr 1
  apply w.sup_congr
  intro p
  simp only [hg.coord_act, v_wact, map_sub, map_mul]

lemma Stable.peak_act (hg : X.Stable g) (w : World) (x : X) (i : X.ι) :
    X.Peak w (X.act g x) i ↔ X.Peak (wact w g) x i := by
  simp only [Peak, hg.size_act, hg.coord_act, v_wact]

variable {x y : X}

lemma Rat.size_eq (hx : X.Rat K x) (h : ∀ z ∈ K, w.v z = w'.v z) :
    X.size w x = X.size w' x :=
  w.sup_congr fun i => h _ (hx i)

lemma Rat.chord_eq (hx : X.Rat K x) (hy : X.Rat K y) (h : ∀ z ∈ K, w.v z = w'.v z) :
    X.chord w x y = X.chord w' x y := by
  unfold chord
  rw [hx.size_eq h, hy.size_eq h]
  congr 1
  exact w.sup_congr fun _ => h _ (K.sub_mem (K.mul_mem (hx _) (hy _))
    (K.mul_mem (hx _) (hy _)))

lemma Rat.over_size (hx : X.Rat K x) : Over K (fun w => X.size w x) :=
  fun _ _ h => hx.size_eq fun _ hz => over_v hz h

lemma Rat.over_chord (hx : X.Rat K x) (hy : X.Rat K y) :
    Over K (fun w => X.chord w x y) :=
  fun _ _ h => hx.chord_eq hy fun _ hz => over_v hz h

end PV

namespace AV

lemma Stable.gap_act {X : AV} (hg : X.Stable g) (w : World) (x y : X) :
    X.gap w (X.act g x) (X.act g y) = X.gap (wact w g) x y := by
  unfold gap
  rw [← hg.surjective.iSup_comp]
  exact iSup_congr fun z => by rw [← hg.act_add, ← hg.act_add, hg.chord_act]

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

private lemma weight_le_of {x y : X}
    (h : ∀ n : ℕ,
      w.v (X.normer n x) * X.size w (n • x) =
      w'.v (X.normer n y) * X.size w' (n • y)) :
    X.weight w x ≤ X.weight w' y := by
  by_contra! hlt
  have hv : 1 < X.weight w x / X.weight w' y := by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2 qi3
                                                    let q2 := weight X w x
                                                    let q3 := weight X w' y
                                                    let q4 : ℝ := Tropic.Op.inv Mist.kit q3
                                                    let q5 : ℝ := Tropic.Op.div Mist.kit q2 q3
                                                    let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                                                    have q7 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                               (Real.log q2) (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                      (Real.log q2) (Real.log q4)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit)))
                                                      (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) 0 (Real.log q4) 21 rfl rfl
                                                    have q8 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                               (Real.log q2) (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                      (Real.log q2) (Real.log q4)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit)))
                                                      (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) 1 (Real.log q3) 21 rfl rfl
                                                    have q9 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                               (Real.log q2) (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                      (Real.log q2) (Real.log q4)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit)))
                                                      (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) 2 (Tropic.Step.zero Mist.kit) 21 rfl rfl
                                                    have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Mist.Rule.log_inv q3)
                                                    have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) rfl)
                                                    have q12 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                                (Real.log q2) (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                      (Real.log q2) (Real.log q4)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit)))
                                                      (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) 21 rfl rfl
                                                    have q13 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                                (Real.log q2) (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                      (Real.log q2) (Real.log q4)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit)))
                                                      (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) 8 (Real.log (Tropic.Step.one Mist.kit)) 21 rfl rfl
                                                    have q14 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                                (Real.log q2) (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                      (Real.log q2) (Real.log q4)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit)))
                                                      (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) 6 (Real.log q5) 21 rfl rfl
                                                    have q15 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))
                                                    have q16 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                                                    have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 q6 21 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) q16
                                                    have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15) _ (Tropic.Lin.rzNeg _ _ _ q17)
                                                    have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 21 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q18
                                                    have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ q19
                                                    have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                    have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q20) (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q21)
                                                    have q24 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                                    have q26 := fun (q23 : Tropic.Good Mist.kit false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q24 (@weight_pos qi1 _ qi2 qi3 w x)
                                                      (Tropic.Step.of_zero Mist.kit q2 true q23)
                                                    have q28 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
                                                    have q29 := Tropic.Step.inv_good Mist.kit q3 q4 rfl true true
                                                    have q32 := fun (q27 : Tropic.Good Mist.kit false false q4) => have q30 := (Iff.mp q29 (Tropic.Step.of_zero Mist.kit q4 true q27) :);
                                                      (@Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q28 (@weight_pos qi1 _ qi2 qi3 w' y) q30 :)
                                                    have q33 := Tropic.Step.prod_nz Mist.kit q2 q4 q5 (Tropic.Op.divRow Mist.kit q2 q3) q26 q32
                                                    have q34 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q33
                                                    have q35 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) (Real.log q5)) true q34
                                                    have q36 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                                (Real.log q2) (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                      (Real.log q2) (Real.log q4)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit)))
                                                      (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))
                                                      (Real.log q5)) 21 rfl rfl
                                                    have q37 := Tropic.Op.leSub Mist.kit q5 (Tropic.Step.one Mist.kit)
                                                    have q39 := Tropic.Op.ltNot Mist.kit (Tropic.Step.one Mist.kit) q5
                                                    have q45 := fun (q43 : ¬Tropic.Good Mist.kit true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q24 (@weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.sign_cover _ _ q43)
                                                    have q48 := fun (q46 : ¬Tropic.Good Mist.kit true false q4) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q28 (@weight_pos qi1 _ qi2 qi3 w' y) (Iff.mp q29
                                                      (Tropic.Step.sign_cover _ _ q46))
                                                    have q49 := Tropic.Step.prod_sign _ _ _ q5 (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Classical.byContradiction q45) (Classical.byContradiction q48)
                                                    have q51 := fun (q42 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit q2 q4 q5 (Tropic.Op.divRow Mist.kit q2 q3) q26 q32 (Tropic.Step.sign_zero _ _ q49 q42)
                                                    have q53 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                                                    have q58 := fun (q56 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q57 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
                                                      (Tropic.Op.leSub Mist.kit q2 q3) q56 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q3 q2) hlt q57 :)
                                                    have q59 := Mist.Rule.bridge_s q2 q3 false q58 (@Iff.mp _ _ q28 (@weight_pos qi1 _ qi2 qi3 w' y))
                                                    have q61 := fun (q1 : ¬1 < q2 / q3) => have q40 := (fun (q38 : ¬Tropic.Op.le Mist.kit q5 (Tropic.Step.one Mist.kit)) => q1 (@Iff.mpr (1 < q2 / q3) _ q39 q38) :); have q41 := (@Iff.mp _
                                                      (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 (Tropic.Step.one Mist.kit))) q37 (Classical.byContradiction q40) :); have q52 := (Mist.Rule.bridge_lr q5
                                                      (Tropic.Step.one Mist.kit) false q41 q51 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q13 q53)
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q12 q52) :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q36 q35) _ q54 :);
                                                      (Tropic.Lin.finish Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2)
                                                                                       (Real.log q4)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))
                                                         (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 8 (fun h =>
                                                         Real.log (Tropic.Step.one Mist.kit)) fun h => q6))) }) true q6 true (Tropic.Pack.spot (Nat.pow 21 9)) (@Tropic.spot_intro _ _ 9 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 3)))))))) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q55) 0 (@Tropic.checked _ _ _ 21 rfl rfl) q59 :)
                                                    exact Classical.byContradiction q61)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X.slack w * X.slack w') hv
  have hn' := hn.trans_le (pow_le_pow_right₀ hv.le (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  apply hn'.not_ge
  rw [div_pow]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := weight X w x ^ n ^ 2
   let q3 := weight X w' y ^ n ^ 2
   let q4 := (slack X).toFun w
   let q5 := (slack X).toFun w'
   let q6 : ℝ := Tropic.Op.inv Mist.kit q3
   let q7 : ℝ := Tropic.Op.div Mist.kit q2 q3
   let q8 := Real.log q7
   let q9 : ℝ := Tropic.Op.mul Mist.kit q4 q5
   let q10 := Real.log q9
   let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
   let q12 := weight X w (n • x)
   let q13 := PV.size X.toPV w (n • x)
   let q14 : ℝ := Tropic.Op.mul Mist.kit q12 q13
   let q15 : ℝ := Tropic.Op.inv Mist.kit q5
   let q16 := weight X w' (n • y)
   let q17 := PV.size X.toPV w' (n • y)
   let q18 : ℝ := Tropic.Op.mul Mist.kit q16 q17
   let q19 := DFunLike.coe (World.v w) (normer X (Nat.cast n) x)
   let q20 : ℝ := Tropic.Op.mul Mist.kit q19 q13
   let q21 := DFunLike.coe (World.v w') (normer X (Nat.cast n) y)
   let q22 : ℝ := Tropic.Op.mul Mist.kit q21 q17
   let q23 : ℝ := Tropic.Op.mul Mist.kit q19 q2
   let q24 : ℝ := Tropic.Op.mul Mist.kit q21 q3
   have q25 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 3 (Real.log q2) 81 rfl rfl
   have q26 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 0 (Real.log q6) 81 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 4 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) 81 rfl rfl
   have q28 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))
   have q29 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) 81 rfl rfl
   have q30 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 6 q8 81 rfl rfl
   have q31 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8
   have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q27 q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q28) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 81 rfl rfl)
     (@Mist.Rule.log_inv q3))) _ q33
   have q35 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) 81 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 11 q10 81 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 9 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) 81 rfl rfl
   have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10
   have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 q11 81 rfl rfl) _ _ q36 _ _ q30 (Tropic.Op.subRow Mist.kit q8 q10)
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38) _ (Tropic.Lin.rzNeg _ _ _ q39)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 81 rfl rfl) rfl)) _ q40
   have q42 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 13 (Real.log q12) 81 rfl rfl
   have q43 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 14 (Real.log q13) 81 rfl rfl
   have q44 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 15 (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) 81 rfl rfl
   have q45 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
   have q46 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q43 _ _ q44 q45)
   have q47 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 16 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 17 _ 81 rfl rfl) _ _ q44 (@Tropic.Op.subRow _ _ _)
   have q48 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 18 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) 81 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 7 (Real.log q4) 81 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 17 (Real.log q14) 81 rfl rfl
   have q51 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q4)
   have q52 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q50 q51)
   have q53 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 20 (Real.log q16) 81 rfl rfl
   have q54 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 21 (Real.log q17) 81 rfl rfl
   have q55 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 22 (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) 81 rfl rfl
   have q56 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17))
   have q57 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 23 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 24 _ 81 rfl rfl) _ _ q55 (@Tropic.Op.subRow _ _ _))
   have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q55 q56) _ q57
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 19 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 81 rfl rfl) (@Mist.Rule.log_inv q5)) _ q58
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q46 _ q52) _ q59
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q41) _ q60
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 26 _ 81 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro _ _ 27 _ 81 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _
     (@Tropic.spot_intro _ _ 28 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 29 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 27 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q63 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 25 (Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) 81 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 24 (Real.log q18) 81 rfl rfl
   have q65 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 19 (Real.log q15) 81 rfl rfl
   have q66 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log q18)
   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q63 _ _ q64 _ _ q65 q66) _ q62
   have q68 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 29 (Real.log q20) 81 rfl rfl
   have q69 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                               (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                               (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                               (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                               fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 33 (Real.log q22) 81 rfl rfl
   have q70 := Tropic.Lin.req _ _ _ _ q68 _ _ q69 (Mist.Rule.eq_log _ _ (h n))
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 32 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 33 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 31 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 30 _ 81 rfl rfl) _ _ q54 _ _ (@Tropic.spot_intro _ _ 31 _ 81 rfl rfl) rfl)) _ q71
   have q73 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 36 _ 81 rfl rfl) _ _ q42 (@Mist.Rule.eq_log q23 q12 (@weight_normer_nat qi1 X qi2 qi3 w n x)))
   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 35 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 36 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 34 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q73
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 26 _ 81 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro _ _ 34 _ 81 rfl rfl) rfl)) _ q74
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 38 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 39 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 37 _ 81 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 39 _ 81 rfl rfl) _ _ q53 (@Mist.Rule.eq_log q24 q16 (@weight_normer_nat qi1 X qi2 qi3 w' n y)))
   have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 30 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ _ 37 _ 81 rfl rfl) rfl) _ q76
   have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q72) _ (Tropic.Lin.rzPlus _ _ _ q75 _ q77)
   have q79 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q78)
   have q81 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q12
   have q82 := Mist.Rule.eq_sign _ _ true (@weight_normer_nat qi1 _ qi2 qi3 w n x)
   have q86 := fun (q80 : Tropic.Good Mist.kit false false q2) => have q83 := (Tropic.Step.prod_sign _ q19 _ q23 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q2 true q80) :); have q84 := (@Iff.mp
     (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q12) q82 q83 :); (@Iff.mp (0 < q12) (¬Tropic.Good Mist.kit true true q12) q81 (@weight_pos qi1 _ qi2 qi3 w (n • x)) q84 :)
   have q88 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q16
   have q89 := Mist.Rule.eq_sign _ _ true (@weight_normer_nat qi1 _ qi2 qi3 w' n y)
   have q90 := @Mist.Abs.basic ℂ Complex.instField (World.v w') (normer X (Nat.cast n) y)
   have q91 := Tropic.Step.inv_good Mist.kit q3 q6 rfl true true
   have q96 := fun (q87 : Tropic.Good Mist.kit false false q6) => have q92 := (Iff.mp q91 (Tropic.Step.of_zero Mist.kit q6 true q87) :); have q93 := (Tropic.Step.prod_sign Mist.kit q21 q3 q24 (@Eq.refl ℝ q24) false true
     (And.left q90) q92 :); have q94 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q16) q89 q93 :);
     (@Iff.mp (0 < q16) (¬Tropic.Good Mist.kit true true q16) q88 (@weight_pos qi1 _ qi2 qi3 w' (n • y)) q94 :)
   have q97 := Tropic.Step.prod_nz Mist.kit q2 q6 q7 (Tropic.Op.divRow Mist.kit q2 q3) q86 q96
   have q98 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q97
   have q99 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) false q98
   have q100 := Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.spot (Nat.pow 81 5)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 q99)
   let q102 : ℝ := Tropic.Step.one Mist.kit
   have q103 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q102 q4)) (Tropic.Op.leSub Mist.kit q102 q4) (Slack.one_le (slack X) w)
   have q105 := fun (q101 : Tropic.Good Mist.kit false false q4) => have q104 := (Mist.Rule.bridge_nn q102 q4 true q103 (Tropic.Step.of_zero Mist.kit q4 true q101) :); (Tropic.Step.pos_one _ q104 :)
   have q107 := Tropic.Step.inv_good Mist.kit q5 q15 rfl true true
   have q108 := Tropic.Step.inv_good Mist.kit q5 q15 rfl false false
   have q110 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q102 q5)) (Tropic.Op.leSub Mist.kit q102 q5) (Slack.one_le (slack X) w')
   have q112 := fun (q106 : Tropic.Good Mist.kit false false q5) => have q109 := (Tropic.Step.of_zero Mist.kit q15 true (Iff.mpr q108 q106) :); have q111 := (Mist.Rule.bridge_nn q102 q5 true q110 (Iff.mp q107 q109) :);
     (Tropic.Step.pos_one _ q111 :)
   have q113 := Tropic.Step.prod_nz Mist.kit q4 q5 q9 rfl q105 q112
   have q114 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) true (Mist.Rule.log_mul _ _ _ rfl q113)
   have q117 := fun (q115 : Tropic.Good Mist.kit false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good Mist.kit true true q12) q81 (@weight_pos qi1 _ qi2 qi3 w (n • x)) (Tropic.Step.of_zero Mist.kit q12 true q115)
   have q120 := Tropic.Step.inv_good Mist.kit q3 q6 rfl true false
   have q125 := fun (q121 : ¬Tropic.Good Mist.kit true false q6) => have q122 := (Tropic.Step.prod_sign Mist.kit q21 q3 q24 (@Eq.refl ℝ q24) false true (And.left q90) (Iff.mp q91 (Tropic.Step.sign_cover _ _ q121)) :); have q123 := (@Iff.mp
     (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q16) q89 q122 :); (@Iff.mp (0 < q16) (¬Tropic.Good Mist.kit true true q16) q88 (@weight_pos qi1 _ qi2 qi3 w' (n • y)) q123 :)
   have q129 := fun (q119 : Tropic.Good Mist.kit false false q21) => have q126 := (Tropic.Step.prod_sign _ _ _ q24 rfl _ _ (Tropic.Step.of_zero Mist.kit q21 true q119) (Iff.mp q120 (Classical.byContradiction q125)) :); have q127 := (@Iff.mp
     (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q16) q89 q126 :); (@Iff.mp (0 < q16) (¬Tropic.Good Mist.kit true true q16) q88 (@weight_pos qi1 _ qi2 qi3 w' (n • y)) q127 :)
   have q131 := Mist.Rule.eq_sign _ _ false (@weight_normer_nat qi1 _ qi2 qi3 w' n y)
   have q132 := Tropic.Step.prod_sign Mist.kit q21 q3 q24 (@Eq.refl ℝ q24) false false (And.left q90) (Iff.mp q120 (Classical.byContradiction q125))
   have q133 := @Iff.mp (Tropic.Good Mist.kit true false q24) (Tropic.Good Mist.kit true false q16) q131 q132
   have q135 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q18)) (Tropic.Op.leSub Mist.kit q15 q18) (@weight_lower qi1 _ qi2 qi3 w' (n • y))
   have q138 := fun (q130 : Tropic.Good Mist.kit false false q17) => have q134 := (Tropic.Step.prod_sign _ _ _ q18 (@Eq.refl ℝ q18) _ _ q133 (Tropic.Step.of_zero Mist.kit q17 true q130) :); have q136 := (Iff.mp q107
     (Mist.Rule.bridge_nn q15 q18 true q135 q134) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q102 q5 true q110 q136) :)
   have q143 := fun (q139 : ¬Tropic.Good Mist.kit true false q17) => have q140 := (Tropic.Step.prod_sign _ _ q17 q18 rfl _ true q133 (Tropic.Step.sign_cover _ _ q139) :); have q141 := (Iff.mp q107
     (Mist.Rule.bridge_nn q15 q18 true q135 q140) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q102 q5 true q110 q141) :)
   have q144 := Tropic.Step.prod_sign Mist.kit q21 q17 q22 (@Eq.refl ℝ q22) false false (And.left q90) (Classical.byContradiction q143)
   have q148 := fun (q118 : Tropic.Good Mist.kit false false q13) => have q145 := (Tropic.Step.prod_sign _ q19 _ q20 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q13 true q118) :);
     have q146 := (@Iff.mp (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true (h n)) q145 :);
     (Tropic.Step.prod_nz Mist.kit q21 q17 q22 rfl q129 q138 (Tropic.Step.sign_zero _ _ q144 q146) :)
   have q149 := Tropic.Step.prod_nz Mist.kit q12 q13 q14 rfl q117 q148
   have q150 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) true (Mist.Rule.log_mul _ _ _ rfl q149)
   have q151 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                                (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                                (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                                (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                                Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 16 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) 81 rfl rfl
   have q153 := Mist.Rule.eq_sign _ _ false (@weight_normer_nat qi1 _ qi2 qi3 w n x)
   have q158 := fun (q154 : ¬Tropic.Good Mist.kit true false q2) => have q155 := (Tropic.Step.prod_sign Mist.kit q19 q2 q23 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q154) :); have q156 := (@Iff.mp
     (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q12) q82 q155 :); (@Iff.mp (0 < q12) (¬Tropic.Good Mist.kit true true q12) q81 (@weight_pos qi1 _ qi2 qi3 w (n • x)) q156 :)
   have q159 := Tropic.Step.prod_sign _ q19 _ q23 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q158)
   have q160 := @Iff.mp (Tropic.Good Mist.kit true false q23) (Tropic.Good Mist.kit true false q12) q153 q159
   have q165 := fun (q161 : ¬Tropic.Good Mist.kit true false q13) => have q162 := (Tropic.Step.prod_sign Mist.kit q19 q13 q20 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q161) :);
     have q163 := (@Iff.mp (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true (h n)) q162 :);
     (Tropic.Step.prod_nz Mist.kit q21 q17 q22 rfl q129 q138 (Tropic.Step.sign_zero _ _ q144 q163) :)
   have q166 := Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q160 (Classical.byContradiction q165)
   have q168 := fun (q152 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit q12 q13 q14 rfl q117 q148 (Tropic.Step.sign_zero _ _ q166 q152)
   have q169 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q4)) (Tropic.Op.leSub Mist.kit q14 q4) (@weight_upper qi1 _ qi2 qi3 w (n • x))
   have q170 := Tropic.Lin.ofGood _ _ true q11 true _ _ q48 (Mist.Rule.bridge_lr q14 q4 false q169 q168)
   have q171 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 16))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q151 q150) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 18))) q170
   have q172 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q35 q114) _ q171
   have q175 := fun (q173 : Tropic.Good Mist.kit false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good Mist.kit true true q16) q88 (@weight_pos qi1 _ qi2 qi3 w' (n • y)) (Tropic.Step.of_zero Mist.kit q16 true q173)
   have q176 := Tropic.Step.prod_nz Mist.kit q16 q17 q18 rfl q175 q138
   have q177 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Real.log q18)) false (Mist.Rule.log_mul _ _ _ rfl q176)
   have q178 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                                (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                                (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                                (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                                Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 23 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Real.log q18)) 81 rfl rfl
   have q181 := fun (q179 : Tropic.Good Mist.kit true true q15) => have q180 := (Mist.Rule.bridge_nn q102 q5 true q110 (@Iff.mp _ _ q107 q179) :); (Tropic.Step.pos_one _ q180 :)
   have q182 := Tropic.Lin.ofGood _ _ true q11 true _ _ q63 (Mist.Rule.bridge_lr q15 q18 false q135 q181)
   have q187 := fun (q183 : Tropic.Good Mist.kit false false q19) => have q184 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Tropic.Step.of_zero Mist.kit q19 true q183) (Classical.byContradiction q158) :); have q185 := (@Iff.mp
     (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q12) q82 q184 :); (@Iff.mp (0 < q12) (¬Tropic.Good Mist.kit true true q12) q81 (@weight_pos qi1 _ qi2 qi3 w (n • x)) q185 :)
   have q188 := Tropic.Step.prod_nz Mist.kit q19 q13 q20 rfl q187 q148
   have q189 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) false (Mist.Rule.log_mul _ _ _ rfl q188)
   have q190 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                                (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                                (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                                (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                                Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 28 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) 81 rfl rfl
   have q191 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 25))) q182 (Tropic.Pack.spot (Nat.pow 81 28)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q190 q189)
   have q192 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 23)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q178 q177) _ q191
   have q193 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                                (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                                (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                                (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                                Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 32 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Real.log q22)) 81 rfl rfl
   have q194 := Tropic.Step.prod_nz Mist.kit q21 q17 q22 rfl q129 q138
   have q195 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Real.log q22)) true (Mist.Rule.log_mul _ _ _ rfl q194)
   have q196 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                                (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                                (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                                (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                                Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 35 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) 81 rfl rfl
   have q197 := Tropic.Step.prod_nz Mist.kit q19 q2 q23 rfl q187 q86
   have q198 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) true (Mist.Rule.log_mul _ _ _ rfl q197)
   have q200 := Tropic.Step.inv_good Mist.kit q3 q6 rfl false false
   have q205 := fun (q199 : Tropic.Good Mist.kit false false q3) => have q201 := (Tropic.Step.of_zero Mist.kit q6 true (Iff.mpr q200 q199) :); have q202 := (Tropic.Step.prod_sign Mist.kit q21 q3 q24 (@Eq.refl ℝ q24) false true
     (And.left q90) (Iff.mp q91 q201) :); have q203 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q16) q89 q202 :);
     (@Iff.mp (0 < q16) (¬Tropic.Good Mist.kit true true q16) q88 (@weight_pos qi1 _ qi2 qi3 w' (n • y)) q203 :)
   have q206 := Tropic.Step.prod_nz Mist.kit q21 q3 q24 rfl q129 q205
   have q207 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) false (Mist.Rule.log_mul _ _ _ rfl q206)
   have q208 := Tropic.spot_intro Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q3)
                                                (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))))
                                                (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                                (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10) fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11)
                                                (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13))
                                                fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) (Tropic.fork Mist.kit 18 (fun h =>
                                                Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h =>
     Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16)
     (Real.log q17)) (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21)
     (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) 38 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) 81 rfl rfl
   have q209 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 35))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q196 q198) (Tropic.Pack.spot (Nat.pow 81 38)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q208 q207)
   have q210 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 32))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q193 q195) _ q209
   have q211 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q172) _ (Tropic.Lin.plus _ _ _ _ _ q192 _ q210)
   have q218 := fun (q216 : ¬Tropic.Good Mist.kit true false q4) => have q217 := (Mist.Rule.bridge_nn q102 q4 true q103 (Tropic.Step.sign_cover _ _ q216) :); (Tropic.Step.pos_one _ q217 :)
   have q219 := Tropic.Step.inv_good Mist.kit q5 q15 rfl true false
   have q222 := fun (q220 : ¬Tropic.Good Mist.kit true false q15) => have q221 := (Mist.Rule.bridge_nn q102 q5 true q110 (Iff.mp q107 (Tropic.Step.sign_cover _ _ q220)) :); (Tropic.Step.pos_one _ q221 :)
   have q223 := Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q218) (Iff.mp q219 (Classical.byContradiction q222))
   have q225 := fun (q215 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q4 q5 q9 rfl q105 q112 (Tropic.Step.sign_zero _ _ q223 q215)
   have q227 := fun (q1 : ¬q2 / q3 ≤ q4 * q5) => have q214 := (fun (q212 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) => have q213 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9))
     (Tropic.Op.leSub Mist.kit q7 q9) q212 :); (q1 q213 :) :); (Tropic.Lin.finish Mist.kit ({ base := 81, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0
                                                                                                (fun h => Real.log q6) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                                                                                (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))))) (Tropic.fork Mist.kit 14
                                                                                                (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q10)
                                                                                                fun h => q10) (Tropic.fork Mist.kit 12 (fun h => q11) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Real.log q13)))
                                                                                                (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) fun h =>
                                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14)
                                                                                                (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q4)) fun h => Real.log q15))))) (Tropic.fork Mist.kit 29
                                                                  (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q16) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q17))
                                                                  (Real.log q18)) fun h => Real.log q18))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q18)) fun h =>
                                                                  Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit
                                                                  (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30
                                                                  (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q17)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                  (Real.log q21) (Real.log q17)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2))))
                                                                  (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q2)) (Real.log q23)) fun h =>
                                                                  Real.log q23) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit
                                                                  (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q3)) (Real.log q24)) fun h => Real.log q24))))) }) true q11 true (Tropic.Pack.spot (Nat.pow 81 12))
                                                                  (@Tropic.spot_intro _ _ 12 _ 81 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 0)) (Tropic.Pack.spot (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 81 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 3)) (Tropic.Pack.spot (Nat.pow 81 0))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 81 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 5)) (Tropic.Pack.spot (Nat.pow 81 6)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 7))
                                                                  (Tropic.Pack.spot (Nat.pow 81 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 81 10)) (Tropic.Pack.spot (Nat.pow 81 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 81 12)) (Tropic.Pack.spot (Nat.pow 81 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 13)) (Tropic.Pack.spot (Nat.pow 81 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 81 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 16)) (Tropic.Pack.spot (Nat.pow 81 17))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 81 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 18)) (Tropic.Pack.spot (Nat.pow 81 7))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 81 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 19)) (Tropic.Pack.spot (Nat.pow 81 8)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 20)) (Tropic.Pack.spot
                                                                  (Nat.pow 81 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 23))
                                                                  (Tropic.Pack.spot (Nat.pow 81 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 22))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 25)) (Tropic.Pack.spot (Nat.pow 81 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 19)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 26)) (Tropic.Pack.spot (Nat.pow 81 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 27))))
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 28)) (Tropic.Pack.spot (Nat.pow 81 29))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 81 27))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 30)) (Tropic.Pack.spot (Nat.pow 81 21)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 32)) (Tropic.Pack.spot
                                                                  (Nat.pow 81 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 29)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 81 33))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 26)) (Tropic.Pack.spot
                                                                  (Nat.pow 81 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 35))
                                                                  (Tropic.Pack.spot (Nat.pow 81 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 34)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 36))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 30)) (Tropic.Pack.spot
                                                                  (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 81 38)) (Tropic.Pack.spot (Nat.pow 81 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 37))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 39))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 20))))))))) (Tropic.Pack.spot (Nat.pow 81 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 10)))
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 81 23)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 25))) (Tropic.Pack.spot (Nat.pow 81 28)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 35))) (Tropic.Pack.spot (Nat.pow 81 38)))))) q211 0
                                                                  (@Tropic.checked _ _ _ 81 rfl rfl) (Mist.Rule.bridge_s q7 q9 false q214 q225) :)
   exact Classical.byContradiction q227)

lemma weight_eq_of {x y : X}
    (h : ∀ n : ℕ,
      w.v (X.normer n x) * X.size w (n • x) =
      w'.v (X.normer n y) * X.size w' (n • y)) :
    X.weight w x = X.weight w' y :=
  le_antisymm (X.weight_le_of h) (X.weight_le_of fun n => (h n).symm)

lemma weight_eq_of_v_eq (h : w.v = w'.v) (x : X) :
    X.weight w x = X.weight w' x :=
  X.weight_eq_of fun _ => by simp [PV.size, World.sup, h]

variable {X}

lemma Stable.weight_act (hg : X.Stable g) (w : World) (x : X) :
    X.weight w (X.act g x) = X.weight (wact w g) x :=
  X.weight_eq_of fun n => by rw [hg.normer_act, ← hg.act_nsmul, hg.size_act, v_wact]

lemma Stable.weight_transport (hg : X.Stable g) (h : ∀ z, w.v (g z) = w'.v z) (x : X) :
    X.weight w (X.act g x) = X.weight w' x := by
  rw [hg.weight_act]
  exact X.weight_eq_of_v_eq (by ext; simp only [v_wact, h]) x

variable {x : X}

lemma Defined.weight_eq (hX : X.Defined K) (hx : X.Rat K x)
    (h : ∀ z ∈ K, w.v z = w'.v z) : X.weight w x = X.weight w' x :=
  X.weight_eq_of fun n => by rw [h _ (hX.normer_mem _ hx), (hX.rat_nsmul n hx).size_eq h]

lemma Defined.over_weight (hX : X.Defined K) (hx : X.Rat K x) :
    Over K (fun w => X.weight w x) :=
  fun _ _ h => hX.weight_eq hx fun _ hz => over_v hz h

lemma Defined.over_log_weight (hX : X.Defined K) (hx : X.Rat K x) :
    Over K (fun w => Real.log (X.weight w x)) :=
  fun _ _ h => congrArg _ (hX.over_weight hx h)

end AV
end SAV
