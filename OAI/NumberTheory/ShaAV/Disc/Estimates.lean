-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Disc.Budget
public import OAI.NumberTheory.ShaAV.Metric.Aff
public import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Metric estimates in a coordinate disc

Here we deduce the chordal estimates, including both the direct comparison
of distances and a lower bound on the image, from affine estimates.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

variable {X : AV} {p : X.Params}

/-- The affine estimates. -/
structure Ready (s : p.System 0) (w : World) (C : ℝ) : Prop extends Budget s w C where
  zero : p.disc w 0 = 0
  ne {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    X.coord (p.disc w t) X.den ≠ 0
  eval {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    p.eval (p.disc w t) = t
  bound {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    w.sup (X.aff (p.disc w t) X.den) ≤ C ^ 2
  lip {t t' : Fin X.g → ℂ} (ht : w.sup t < discRadius C)
      (ht' : w.sup t' < discRadius C) :
    w.sup (X.aff (p.disc w t) X.den - X.aff (p.disc w t') X.den) ≤ C ^ 9 * w.sup (t - t')
  inverse {y : X} (hy : X.coord y X.den ≠ 0)
      (ha : w.sup (X.aff y X.den - X.aff 0 X.den) < solveRadius C)
      (ht : w.sup (p.eval y) < solveRadius C) :
    p.disc w (p.eval y) = y
  analytic (j) :
    w.Analytic (fun _ => solveRadius C) (fun t => X.aff (p.disc w t) X.den j)

variable {s : p.System 0} {w : World} {C : ℝ}

lemma Budget.eval_sub_le (h : Budget s w C) (x y : X) :
    w.sup (p.eval x - p.eval y) ≤ C ^ 2 * w.sup (X.aff x X.den - X.aff y X.den) := by
  let d := X.aff x X.den - X.aff y X.den
  refine w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
                       have q3 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) (World.sup w
                         (PV.aff X.toPV x (AV.den X) - PV.aff X.toPV y (AV.den X))))
                       have q4 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (PV.aff X.toPV x (AV.den X) - PV.aff X.toPV y (AV.den X))
                       have q5 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ q3 false false q2 q4
                       have q6 := fun (q1 : (¬0 ≤ C ^ 2 * World.sup w (PV.aff X.toPV x (AV.den X) - PV.aff X.toPV y (AV.den X)) :)) => q1 q5
                       exact Classical.byContradiction q6)) fun a => ?_
  rw [Pi.sub_apply, eval_eq, eval_eq, ← Finset.sum_sub_distrib]
  have h0 : 0 ≤ C * w.sup d := by (set_option backward.isDefEq.respectTransparency false in
                                   have q3 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit C (World.sup w d))
                                   have q4 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (PV.aff X.toPV x (AV.den X) - PV.aff X.toPV y (AV.den X))
                                   have q7 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                                   have q8 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q7 (one h)
                                   have q12 := fun (q1 : ¬0 ≤ C * World.sup w d) => have q6 := (fun (q2 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) =>
                                     have q5 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit C (World.sup w d)
                                     (OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit C (World.sup w d)) q3 false false q2 q4 :); (q1 q5 :) :); have q9 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np
                                     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q8 q6 :);
                                     have q10 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q9 :);
                                     (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q10 :)
                                   exact Classical.byContradiction q12)
  refine (w.v_sum _ _ h0 ?_).trans ?_
  · intro j _
    rw [← mul_sub, map_mul]
    exact mul_le_mul (h.mat a j) (w.le_sup d j) (w.v.nonneg _) h.pos.le
  · rw [Finset.card_univ]
    change _ ≤ _ * w.sup d
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.loss w (Nat.cast (Fintype.card X.ι))
     let q3 := World.sup w d
     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit C q3
     let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
     let q6 := Real.log q5
     let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) q3
     let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
     have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 0 (Real.log C) 33 rfl rfl
     have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 1 (Real.log q3) 33 rfl rfl
     have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 2 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) 33 rfl rfl
     have q12 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
     have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12
     have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 33 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 33 rfl rfl) _ _ q11 (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))
     have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q13 _ q14
     have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 5 (Real.log q2) 33 rfl rfl
     have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 4 (Real.log q4) 33 rfl rfl
     have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) 33 rfl rfl
     have q19 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4))
     have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q19
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) 33 rfl rfl
     have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 8 q6 33 rfl rfl
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q18 q23
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q24
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q20 _ q25
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q15 _ q26
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 33 rfl rfl) _ _ q9 1 2
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 33 rfl rfl) _ _ q10 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 33 rfl rfl) rfl))
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 13 q8 33 rfl rfl
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 12 (Real.log q7) 33 rfl rfl
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q22 q31
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q32
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 14 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) 33 rfl rfl
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q34 _ _ q9 _ _ q16 q35
     have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q36
     have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 33 rfl rfl) _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 33 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 33 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _ q37
     have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q28 _ q38
     have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q39
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q40
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
     have q48 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (PV.aff X.toPV x (AV.den X) - PV.aff X.toPV y (AV.den X))
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q7) false false q47 q48
     have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))
       (Real.log q4)) 33 rfl rfl
     have q67 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
     have q83 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
            (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
       Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)))) }) 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) 33 rfl rfl
     have q88 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
     have q89 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q88 (one h)
     have q92 := fun (q86 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => have q87 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q86 :);
       have q90 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q89 q87 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q90 :)
     have q93 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit C q3 q4 (@Eq.refl ℝ q4) false false (Classical.byContradiction q92) q48
     have q97 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 C
     have q98 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 C)) q97 (card h)
     have q110 := fun (q1 : (¬q2 * (C * q3) ≤ C ^ 2 * q3 :)) => have q46 := (fun (q43 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7)) => have q45 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7)) q44 q43 :); (q1 q45 :) :); have q53 := (fun
       (q42 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) => have q50 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q5 rfl q42 :);
       have q51 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q50 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q46 q49 q51 :) :);
       have q54 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q53 :); have q55 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) false q54 :);
       have q57 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q56 q55 :); have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q41 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3)) q57 :);
       have q62 := (fun (q59 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) =>
       have q60 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q59 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q46 q49 q60 :) :);
       have q63 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q62 :); have q64 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) false q63 :);
       have q65 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q21 q64 :); have q73 := (fun (q66 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) => have q68 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
       (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q67 q66 :);
       have q69 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit C q3 q4 (@Eq.refl ℝ q4) q68 :);
       have q70 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q5 rfl q69 :);
       have q71 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q70 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q46 q49 q71 :) :); have q79 := (fun
       (q74 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) => have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit C q3 q4 rfl q74 :);
       have q76 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q5 rfl q75 :);
       have q77 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q76 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q46 q49 q77 :) :);
       have q80 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q73 q79 :); have q81 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q80 :);
       have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) true q81 :);
       have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q83 q82 :); have q96 := (fun (q85 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
       have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q5 rfl _ false q85 q93 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q46 q49 q94 :) :);
       have q99 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 C false q98 q96 :); have q100 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q34 q99 :);
       have q101 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11))) q84 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14))) q100 :); have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) q65 _ q101 :);
       have q103 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q58 _ q102 :); have q107 := (fun (q104 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) =>
       have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q49 q104 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q73 q79 q105 :) :);
       have q108 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q5 q7 false q46 q107 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 33, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
               OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
               (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log C) (Real.log q3)) (Real.log q4)) fun h => Real.log q4)
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => Real.log q2) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
               (Real.log q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
          Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) (Real.log q3)) (Real.log q7)) fun h =>
          Real.log q7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => q8) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
          (Real.log C)))) }) true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 33 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 33 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) 1)
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 10)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 10)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 33 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14)))))) q103 0
          (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 33 rfl rfl) q108 :)
     exact Classical.byContradiction q110)

namespace Ready

variable (h : Ready s w C) {t t' : Fin X.g → ℂ}

include h

lemma chord_le (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    X.chord w (p.disc w t) (p.disc w t') ≤ C ^ 10 * w.sup (t - t') :=
  (X.chord_le_aff w (h.ne (h.relax ht)) _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 := World.loss w 2
                                                      let q4 := World.sup w (PV.aff X.toPV (disc p w t) (den X) - PV.aff X.toPV (disc p w t') (den X))
                                                      let q5 := World.sup w (t - t')
                                                      let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q3 q4
                                                      let q7 := Real.log q6
                                                      let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10) q5
                                                      let q9 := Real.log q8
                                                      let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9
                                                      let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 9
                                                      let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q11 q5
                                                      have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 0 (Real.log q3) 55 rfl rfl
                                                      have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 1 (Real.log q4) 55 rfl rfl
                                                      have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 2
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) 55 rfl rfl
                                                      have q16 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4))
                                                      have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16
                                                      have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 3
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                                        (Real.log q4)) q7) 55 rfl rfl
                                                      have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 4 q7 55 rfl rfl
                                                      have q20 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q3) (Real.log q4)) q7
                                                      have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q15 q20
                                                      have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q21
                                                      have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ q22
                                                      have q24 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 5 (Real.log
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) 55 rfl rfl
                                                      have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 7 (Real.log q5) 55 rfl rfl
                                                      have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 8
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) 55 rfl rfl
                                                      have q27 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5))
                                                      have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 q27
                                                      have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q28
                                                      have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 9
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)) q9) 55 rfl rfl
                                                      have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 10 q9 55 rfl rfl
                                                      have q32 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)) q9
                                                      have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q26 q32
                                                      have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q33
                                                      have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 55 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 55 rfl rfl) 1 10
                                                        (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 10)) _ q34
                                                      have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q35
                                                      have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 55 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 55 rfl rfl) 1 9
                                                        (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 9))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 55 rfl rfl) _ _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 55 rfl rfl) rfl)
                                                      have q38 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 q9
                                                      have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 q10 55 rfl rfl) _ _ q31 _ _ q19 q38
                                                      have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q39
                                                      have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q37
                                                      have q42 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 14
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) 55 rfl rfl
                                                      have q43 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 15 (Real.log q12) 55 rfl rfl
                                                      have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 13
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) 55 rfl rfl
                                                      have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q11) (Real.log q5)) (Real.log q12)
                                                      have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q42 _ _ q43 _ _ q44 q45
                                                      have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q46
                                                      have q48 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 16
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q12)) 55 rfl rfl
                                                      have q49 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q12)
                                                      have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q48 _ _ q43 _ _ q14 q49
                                                      have q51 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)
                                                      have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 17 _ 55 rfl rfl) _ _
                                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 55 rfl rfl) _ _ q13 q51
                                                      have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q52
                                                      have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q53
                                                      have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ q54
                                                      have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q55
                                                      have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q10 _ q56
                                                      have q60 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
                                                      have q63 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10) 5 rfl
                                                      have q64 := @Finite.of_fintype (Fin (g X)) (Fin.fintype (g X))
                                                      have q65 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false false q63 (@World.sup_nonneg w _ q64 (t - t'))
                                                      have q67 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (PV.aff X.toPV (disc p w t) (den X) - PV.aff X.toPV (disc p w t') (den X))
                                                      have q86 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C q11 4 rfl true
                                                      have q87 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q11 8 rfl
                                                      have q88 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10) 9 rfl
                                                      have q92 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 C
                                                      have q93 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 C)) q92 (Budget.two (toBudget h))
                                                      have q107 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q12
                                                      have q108 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q12)) q107 (lip h ht ht')
                                                      have q140 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                        ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                             q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (Real.log q5)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) 17
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)) 55 rfl rfl
                                                      have q151 := fun (q1 : (¬q3 * q4 ≤ C ^ 10 * q5 :)) => have q62 := (fun (q59 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8)) => have q61 := (@Iff.mpr _
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8)) q60 q59 :); (q1 q61 :) :); have q70 := (fun
                                                        (q58 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
                                                        have q66 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q58 :);
                                                        have q68 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) true false q66 q67 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q68 :) :); have q76 := (fun
                                                        (q72 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) => have q73 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q72 :);
                                                        have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 rfl true false q73 q67 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q74 :) :); have q80 := (fun
                                                        (q71 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
                                                        have q77 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q71 :);
                                                        have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q76) q77 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q78 :) :);
                                                        have q81 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 rfl q70 q80 :);
                                                        have q82 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q81 :); have q83 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                                        (Real.log q4)) q7) false q82 :); have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q83 :); have q97 := (fun
                                                        (q85 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) => have q89 := (@Iff.mp
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q88 q85 :); have q90 := (@Iff.mpr
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11)
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q87 q89 :);
                                                        have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q90 :);
                                                        have q94 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 C true q93 (Iff.mp q86 q91) :);
                                                        have q95 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 rfl true false q94 q67 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q95 :) :); have q104 := (fun
                                                        (q99 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q11) =>
                                                        have q100 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q99 :); have q101 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 C true q93 (Iff.mp q86 q100) :);
                                                        have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 rfl true false q101 q67 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q102 :) :); have q112 := (fun
                                                        (q98 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) =>
                                                        have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q98 :);
                                                        have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q104) q105 :);
                                                        have q109 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q4 q12 true q108 q106 :);
                                                        have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) false true (Classical.byContradiction q76) q109 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q110 :) :); have q113 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q97 q112 :);
                                                        have q114 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q113 :); have q115 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)) q9) true q114 :);
                                                        have q116 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q30 q115 :); have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 3)) q84 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                        (Nat.pow 55 9))) q116 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q57 _ q117 :); have q124 := (fun
                                                        (q119 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11) =>
                                                        have q120 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q119 :);
                                                        have q121 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 C true q93 (Iff.mp q86 q120) :);
                                                        have q122 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 rfl true false q121 q67 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q122 :) :);
                                                        have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q11 q5 q12 (@Eq.refl ℝ q12) q124 q112 :);
                                                        have q126 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q125 :); have q127 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                        (Real.log q5)) (Real.log q12)) false q126 :); have q128 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q42 q127 :); have q132 := (fun
                                                        (q129 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) =>
                                                        have q130 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q76) q129 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q130 :) :); have q133 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 q12 false q108 q132 :);
                                                        have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q48 q133 :); have q138 := (fun
                                                        (q135 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) =>
                                                        have q136 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) true false q135 q67 :);
                                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q8 false q62 q65 q136 :) :); have q139 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 C false q93 q138 :);
                                                        have q141 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q140 q139 :); have q142 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 16))) q134 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 17))) q141 :); have q143 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 14)) q128 _ q142 :); have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q118 _ q143 :); have q148 := (fun
                                                        (q145 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) =>
                                                        have q146 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q65 q145 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q97 q112 q146 :) :);
                                                        have q149 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q6 q8 false q62 q148 :);
                                                        (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                                                           ({ base := 55, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
                                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4)
                                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                                (Real.log q3) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                                (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q4)) q7))
                                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                                (fun h => q7) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C)
                                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q5) fun h =>
                                                                OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                                (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)))))
                                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q5)) q9) fun h => q9)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q10) fun h => Real.log q11))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) (Real.log q5)) fun h =>
                                                           OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11)
                                                           (Real.log q5)) (Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q12)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                           (Real.log q4) (Real.log q12)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C))))) }) true q10 true
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 11)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 55 rfl rfl)
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 1)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 3))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 2))))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 5)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 6)) 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 5))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 8)))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 9))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                           (Nat.pow 55 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 11))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 4)))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 12)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 6)) 9)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 7)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 13)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 13))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 15)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 1)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 6)))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 0)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 9)))))
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 55 17)))))) q144 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 55 rfl rfl) q149 :)
                                                      exact Classical.byContradiction q151))

lemma le_chord (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    w.sup (t - t') ≤ C ^ 6 * X.chord w (p.disc w t) (p.disc w t') := by
  have u := h.eval_sub_le (p.disc w t) (p.disc w t')
  replace ht := h.relax ht
  replace ht' := h.relax ht'
  rw [h.eval ht, h.eval ht'] at u
  have v := X.aff_sub_le_of_bounds w (h.ne ht) (h.ne ht') (h.bound ht) (h.bound ht')
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.sup w (t - t')
   let q3 := PV.chord X.toPV w (disc p w t) (disc p w t')
   let q4 := Real.log q3
   let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6) q3
   let q6 := Real.log q5
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q6
   let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
   let q9 := World.sup w (PV.aff X.toPV (disc p w t) (den X) - PV.aff X.toPV (disc p w t') (den X))
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q8 q9
   let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q8 2
   let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q11 q3
   have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 0 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) 53 rfl rfl
   have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 2 q4 53 rfl rfl
   have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) 53 rfl rfl
   have q16 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4)
   have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16
   have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q17
   have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) 53 rfl rfl
   have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 5 q6 53 rfl rfl
   have q21 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q15 q21
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ q22
   have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 53 rfl rfl) 1 6 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 6)) _ q23
   have q25 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 8 (Real.log q8) 53 rfl rfl
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 1 (Real.log C) 53 rfl rfl
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q26 _ _ q27 _ _ q25
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q28
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q29 3
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q26 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 53 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 53 rfl rfl) rfl)
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q6
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 q7 53 rfl rfl) _ _ q20 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 53 rfl rfl) q32
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q33
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q31
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q35
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 13 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10)) 53 rfl rfl
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 12 (Real.log q10) 53 rfl rfl
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 7 (Real.log q2) 53 rfl rfl
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10)
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q37 _ _ q38 _ _ q39 q40
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 53 rfl rfl) _ _ q26 1 2
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q8 2))
   have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ q42
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 53 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 53 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 10 _ 53 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ q43
   have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 16 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4)
     (Real.log q12)) 53 rfl rfl
   have q46 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 17 (Real.log q12) 53 rfl rfl
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 15 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) 53 rfl rfl
   have q48 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12)
   have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q47 q48
   have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q49
   have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 18 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9) (Real.log q12)) 53 rfl rfl
   have q52 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 9 (Real.log q9) 53 rfl rfl
   have q53 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9) (Real.log q12)
   have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q46 _ _ q52 q53
   have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q54
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 53 rfl rfl) q4 _ q14 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 53 rfl rfl) rfl) _ q55
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q56
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q57
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q58
   have q62 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q5
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6) 3 rfl
   have q66 := PV.chord_nonneg X.toPV w (disc p w t) (disc p w t')
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false false q65 q66
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q8 1 rfl
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q8 q11 1 (@Eq.refl ℝ q11)
   have q70 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q8 1 rfl
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6) 5 rfl
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q9 q12
   have q78 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q12)) q77 v
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q10
   have q82 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q10)) q81 u
   have q87 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit q8 q11 1 rfl
   have q117 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
     (Real.log q12))))) }) 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9))
     (Real.log q10)) 53 rfl rfl
   have q152 := fun (q1 : (¬q2 ≤ C ^ 6 * q3 :)) => have q64 := (fun (q61 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q5)) => have q63 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q5)) q62 q61 :); (q1 q63 :) :); have q85 := (fun (q60 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) => have q72 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q71 q60 :); have q73 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q70 q72 :); have q74 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) q69 q73 :);
     have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q74 :); have q76 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q75 q66 :);
     have q79 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q9 q12 true q78 q76 :); have q80 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q68 q79 :);
     have q83 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q82 q80 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q64 q67 q83 :) :); have q94 := (fun
     (q86 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) => have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q86 :);
     have q89 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q87 q88 :); have q90 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q9 q12 true q78 q89 :);
     have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q68 q90 :); have q92 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q82 q91 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q64 q67 q92 :) :); have q95 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q85 q94 :);
     have q96 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q95 :); have q97 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) true q96 :); have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q19 q97 :); have q107 := (fun
     (q99 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) => have q100 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) q69 q99 :); have q101 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q100 :);
     have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q101 q66 :); have q103 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q9 q12 true q78 q102 :);
     have q104 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q68 q103 :); have q105 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q82 q104 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q64 q67 q105 :) :); have q113 := (fun (q108 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) =>
     have q109 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q9 true q108 :); have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q68 q109 :);
     have q111 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q82 q110 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q64 q67 q111 :) :);
     have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) q107 q113 :); have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q114 :);
     have q116 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) false q115 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q117 q116 :);
     have q119 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 4))) q98 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 53 11)) q118 :); have q120 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q59 _ q119 :); have q128 := (fun
     (q121 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11) => have q122 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 true q121 :);
     have q123 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q122 q66 :); have q124 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q9 q12 true q78 q123 :);
     have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q68 q124 :); have q126 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q82 q125 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q64 q67 q126 :) :); have q129 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q11 q3 q12 (@Eq.refl ℝ q12) q128 q94 :);
     have q130 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q129 :); have q131 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12)) false q130 :);
     have q132 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q45 q131 :); have q137 := (fun (q133 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) =>
     have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q68 q133 :); have q135 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q82 q134 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q64 q67 q135 :) :); have q138 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q9 q12 false q78 q137 :);
     have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q51 q138 :); have q140 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 16)) q132
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 18))) q139 :); have q141 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q64 q67 :);
     have q142 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q10 false q82 q141 :); have q143 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q37 q142 :);
     have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 13))) q143 _ q140 :);
     have q145 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q120 _ q144 :); have q149 := (fun (q146 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) =>
     have q147 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q67 q146 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q85 q94 q147 :) :);
     have q150 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q2 q5 false q64 q149 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
        ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4) fun h =>
             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4))
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) q4) q6) fun h => q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => q7)
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => Real.log q9) fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10))
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q10))))
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q11) q4) (Real.log q12))
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q12) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
        (Real.log q12))))) }) true q7 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 6)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 53 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 1)) 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 2)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 3)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 8)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 1)) 2)))) 3) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 8))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 10))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 13))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 14)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 8)) 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 15)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 15))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 18))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 9)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 16))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 18)))))) q145 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 53 rfl rfl) q150 :)
   exact Classical.byContradiction q152)

set_option maxHeartbeats 4000000 in
lemma surj {y} (hy : X.chord w y 0 < (C ^ 30)⁻¹) :
    ∃ t, w.sup t < discRadius C ∧ p.disc w t = y := by
  have ha0 := w.sup_le h.pos.le h.aff
  have hn0 := h.reg.1
  obtain ⟨hn, ha⟩ := X.aff_bound_of_chord w hn0 ha0 (y := y) (by
    rw [X.chord_comm]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := PV.chord X.toPV w y 0
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := World.loss w 2
     let q5 := Real.log q4
     let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log C)
     let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q4 C
     let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
     let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q7
     let q10 := Real.log q9
     let q11 := Real.log q2
     let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 30)
     let q13 := Real.log q12
     let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q13 q11
     let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
     let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q15)
     let q17 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 899) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => q5) fun (h : Nat) => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 2) (fun (h : Nat) => q6) fun (h : Nat) => q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 4) (fun (h : Nat) => Real.log q7) fun (h : Nat) => q10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) =>
       OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => q11) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 30))) fun
       (h : Nat) => q13)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => q14)
       fun (h : Nat) => q16) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (fun (h : Nat) => Real.log q15) fun (h : Nat) =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q11 q5))))
     have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 0 q5 899 rfl rfl
     have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 1 (Real.log C) 899 rfl rfl
     have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 2 q6 899 rfl rfl
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 (@Eq.refl ℝ q6)
     have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 3 q8 899 rfl rfl
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 4 (Real.log q7) 899 rfl rfl
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q6 (Real.log q7)
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q20 q24
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q25
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q26
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 5 q10 899 rfl rfl
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 6 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 899 rfl rfl
     have q30 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q7
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q23 _ _ q29 q30
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 8 q11 899 rfl rfl
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q10 q11
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q11) 899 rfl rfl
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q34 _ _ q32 _ _ q28 q33
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ q35
     have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q36
     have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 10 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 30)) 899 rfl rfl
     have q39 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 30
     have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q38 _ _ q19 _ _ q39
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log C)
     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q17 9 _ 899 rfl rfl) _ _ q19 _ _ q18 q41
     have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q42 29
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ q40
     have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 13 q16 899 rfl rfl
     have q46 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 14 (Real.log q15) 899 rfl rfl
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q15)
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q18 q47
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q17 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 0)))) q48
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q49 28
     have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 12 q14 899 rfl rfl
     have q52 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q17 11 q13 899 rfl rfl
     have q53 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q13 q11
     have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q32 _ _ q52 q53
     have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q54
     have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q50
     have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q17 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q17 q13 _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q17 11 q13 899 rfl rfl) _ _ q38 _ _ q29 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q56
     have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q57
     have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q37 _ q58
     have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q14 _ q59
     have q62 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q4 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)
     have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q17 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q17 q13 _ q52 _ _ q38 _ _ q29
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)))
     have q65 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q11 q5
     have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q17 15 _ 899 rfl rfl) _ _ q18 _ _ q32 q65
     have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q66 29
     have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q48 59
     have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q67 _ q68
     have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q69
     have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q64 _ q70
     have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q17 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q17 _
       (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q17 _ q21 30) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q17 _ q26 30)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q17 _
       (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q17 _ q31 30) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q17 _ q35 30))) _ q71
     have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q14 _ q72
     have q74 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
     have q75 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q74
     have q76 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 q75
     have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 6)) q76 29
     have q79 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q15
     have q83 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
     let q89 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q12 q2
     have q90 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q12
     have q91 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q12 q2
     have q93 := fun (q88 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q89) => have q92 := (@Iff.mpr _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q89) q91 q88 :); (Iff.mp q90 hy q92 :)
     have q94 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q12) true true
     have q95 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 30) 29 rfl
     have q99 := fun (q87 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) => have q96 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 30))
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q87 :); have q97 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q96 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q12 q2 false q93 (PV.chord_nonneg X.toPV w y 0) (Iff.mpr q94 q97) :)
     have q107 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q9 q2
     have q109 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q9
     have q113 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q7 q9 (@Eq.refl ℝ q9) false false
     have q114 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q7 q9 (@Eq.refl ℝ q9) true false
     have q116 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
     have q117 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4)) q116
       (PV.chord_le X.toPV w y 0)
     have q119 := fun (q115 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q4) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q2 q4 true q117 q115 (PV.chord_nonneg X.toPV w y 0)
     have q121 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 C
     have q122 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 C)) q121 (Budget.two
       (toBudget h))
     have q124 := fun (q120 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4 C true q122 q120 (Classical.byContradiction q119)
     have q125 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q119) (Classical.byContradiction q124)
     have q141 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) true Real.log_one
     have q142 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q46 q141
     have q143 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 14))) q142 59
     have q156 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 0
     have q176 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) false Real.log_one
     have q177 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q46 q176
     have q178 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 14)) q177 28
     have q209 := fun (q1 : ¬q2 < (q4 * C)⁻¹) => have q110 := (fun (q108 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q9 q2) => q1 (Iff.mpr q109 q108) :); have q111 := (@Iff.mp _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q2)) q107 (Classical.byContradiction q110) :);
       have q153 := (fun (q63 : ¬(q4 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q80 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q63) :); have q81 := (@Iff.mp (q4 = 1)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q15)) q79 q80 :);
       have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q81 :); have q86 := (fun (q78 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
       have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q78 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4 q15 false q82 q83 q84 :) :);
       have q100 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 C q7 rfl q86 q99 :); have q101 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q100 :);
       have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q8 false q101 :); have q103 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q22 q102 :);
       have q104 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3)) q103 30 :); have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q77 _ q104 :);
       have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q73 _ q105 :); have q128 := (fun (q112 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) =>
       have q126 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q114 q125) q112 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 C q7 rfl q86 q99
       (Iff.mp q113 q126) :) :); have q129 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q9 q2 false q111 q128 :); have q130 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ q34 q129 :);
       have q131 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7))) q130 30 :); have q136 := (fun
       (q132 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q133 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q9 q2 true q111 q132 :);
       have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q114 q125) q133 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 C q7 (@Eq.refl ℝ q7) q86 q99
       (Iff.mp q113 q134) :) :); have q137 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q4 false q117 q136 :); have q138 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q17 15 _ 899 rfl rfl) q137 :); have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 15))) q138 29 :); have q140 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q131 _ q139 :);
       have q144 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q81 :); have q145 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q16 true q144 :);
       have q146 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q17 true q14 true q16 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13)) q45 q145 :);
       have q147 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times OAI.NumberTheory.RankCircuits.Mist.kit q17 true q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 13))) q146 59 :); have q148 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q143 _ q147 :); have q149 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q140 _ q148 :);
       have q150 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q106 _ q149 :); have q151 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q12 q2 false q93 q136 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q17 true q14 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 12)) q51 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 2)))) 30) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 2))))) 30))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 6)))) 30) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 5)))) 30)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 10)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 1)) 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 11))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 6)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 12))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 15))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8)))) 29) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 14)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0)))) 59))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 6)) 29) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3)) 30)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7))) 30) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 15))) 29)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 14))) 59) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13))) 59)))) q150 0
       (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q17 _ 899 rfl rfl) q151 :) :); have q154 := (@Iff.mp (q4 = 2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) q62 (And.left (Classical.byContradiction q153)) :);
       have q155 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q154 :); have q159 := (fun (q61 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
       have q157 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q61 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4
       (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q155 q156 q157 :) :); have q160 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 C q7 rfl q159 q99 :);
       have q161 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q160 :); have q162 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q8 false q161 :);
       have q163 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q22 q162 :); have q167 := (fun (q164 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) =>
       have q165 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q114 q125) q164 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 C q7 (@Eq.refl ℝ q7) q159 q99
       (Iff.mp q113 q165) :) :); have q168 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q9 q2 false q111 q167 :); have q169 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ q34 q168 :);
       have q170 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3)) q163 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 7))) q169 :); have q171 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q60 _ q170 :); have q172 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4
       (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q155 q156 :); have q173 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 C false q122 q172 :);
       have q174 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q17 9 _ 899 rfl rfl) q173 :);
       have q175 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 9))) q174 29 :);
       have q180 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7))) q169 30 :); have q185 := (fun
       (q181 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q182 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q9 q2 true q111 q181 :);
       have q183 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q114 q125) q182 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q4 C q7 (@Eq.refl ℝ q7) q159 q99
       (Iff.mp q113 q183) :) :); have q186 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q4 false q117 q185 :); have q187 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q17 15 _ 899 rfl rfl) q186 :); have q188 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 15))) q187 29 :); have q189 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q180 _ q188 :); have q195 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3)) q163 30 :); have q196 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q77 _ q195 :);
       have q197 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q73 _ q196 :); have q199 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q12 q2 false q93 q185 :); have q201 := (fun
       (q179 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q15)) =>
       have q190 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 q15 false (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q179) q172 :);
       have q191 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ q45 q190 :); have q192 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times OAI.NumberTheory.RankCircuits.Mist.kit q17 true q14
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13))) q191 59 :); have q193 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q143 _ q192 :);
       have q194 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q189 _ q193 :); have q198 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q197 _ q194 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q17 true q14 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 12)) q51 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 2)))) 30) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 2))))) 30))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 6)))) 30) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 5)))) 30)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 10)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 1)) 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 11))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 6)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 12))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 15))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8)))) 29) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 14)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0)))) 59))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 6)) 29) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3)) 30)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7))) 30) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 15))) 29)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 14))) 59) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13))) 59)))) q198 0
       (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q17 _ 899 rfl rfl) q199 :) :); have q202 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_l q4 q15 false (Classical.byContradiction q201) q83 :);
       have q203 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q14 false _ _ q45 q202 :); have q204 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 899 13)) q203 28 :); have q205 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q178 _ q204 :); have q206 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q175 _ q205 :);
       have q207 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q171 _ q206 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q17 true q14 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 12))
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 899 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 899 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 4)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 899 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 0)))) 29) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 899 10)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 1)) 30))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 899 6))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 899 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 899 0))))) 28))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 9))) 29) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 899 14)) 28) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 899 13)) 28)))) q207 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q17 _ 899 rfl rfl) q199 :)
     exact Classical.byContradiction q209))
  have hd : w.sup (X.aff y X.den - X.aff 0 X.den) < (C ^ 27)⁻¹ := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.sup w (PV.aff X.toPV y (den X) - PV.aff X.toPV 0 (den X))
     have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 27
     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 27
     let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4
     let q6 := PV.chord X.toPV w y 0
     let q7 := World.sup w (PV.aff X.toPV y (den X))
     let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q6 q7
     let q9 := Real.log q8
     let q10 := World.sup w (PV.aff X.toPV 0 (den X))
     let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q8 q10
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q13 := World.loss w 2
     let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q13 C
     let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 30
     let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q15
     let q17 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q16) (Real.log q6)
     have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 0
       (Real.log q4) 111 rfl rfl
     have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 1
       (Real.log C) 111 rfl rfl
     have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q18 _ _ q19 _ _ q3
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q20
     have q22 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 111 rfl rfl) _ _ q18 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 111 rfl rfl) q22
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q23
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 4
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) 111 rfl rfl
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 5
       (Real.log q2) 111 rfl rfl
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 2
       (Real.log q5) 111 rfl rfl
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q28
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 6
       (Real.log q6) 111 rfl rfl
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 7
       (Real.log q7) 111 rfl rfl
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 8
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) 111 rfl rfl
     have q33 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q34
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q35
     have q37 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 9
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) 111 rfl rfl
     have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13)
       (Real.log C))))) }) 10 q9 111 rfl rfl
     have q39 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9
     have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q37 _ _ q38 _ _ q32 q39
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q40
     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q38 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 111 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 111 rfl rfl) rfl
     have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ q42
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 13
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11)) 111 rfl rfl
     have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 14
       (Real.log q11) 111 rfl rfl
     have q46 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 12
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) 111 rfl rfl
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11)
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q44 _ _ q45 _ _ q46 q47
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q48
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 15
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) 111 rfl rfl
     have q51 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)
     have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q50 _ _ q45 _ _ q26 q51
     have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ q52
     have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ q53
     have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q54
     have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 19
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14)) 111 rfl rfl
     have q57 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 20
       (Real.log q14) 111 rfl rfl
     have q58 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 18
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) 111 rfl rfl
     have q59 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14)
     have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q58 q59
     have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q60
     have q62 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)
     have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 21 _ 111 rfl rfl) _ _ q57 _ _ q31 q62
     have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q61 _ q63
     have q65 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 16
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C)) 111 rfl rfl
     have q66 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 11
       (Real.log q10) 111 rfl rfl
     have q67 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C)
     have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q65 _ _ q19 _ _ q66 q67
     have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 17 _ 111 rfl rfl) _ _ q19 _ _ q58 rfl
     have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q68 _ q69
     have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q70 _ q64
     have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 22 _ 111 rfl rfl) _ _ q19 1 30
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 30)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 23 _ 111 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 22 _ 111 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 111 rfl rfl)
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q15)))
     have q73 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q16) (Real.log q6)
     have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 24 q17 111 rfl rfl) _ _ q30 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 23 _ 111 rfl rfl) q73
     have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q74
     have q76 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)
     have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 25 _ 111 rfl rfl) _ _ q19 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 17 _ 111 rfl rfl) q76
     have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ q77
     have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q72 _ q78
     have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q71 _ q79
     have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q80
     have q82 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q17 _ q81
     have q83 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q2
     have q85 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q5
     have q90 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q6 q16
     have q91 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q16 q6
     have q93 := fun (q89 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q16 q6)) => have q92 := (@Iff.mpr _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q16 q6)) q91 q89 :); (Iff.mp q90 hy q92 :)
     have q94 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q15 q16 (@Eq.refl ℝ q16) true true
     have q95 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q15 29 rfl
     have q96 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q4 26 rfl
     have q97 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 (@Eq.refl ℝ q5) false false
     have q98 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 (@Eq.refl ℝ q5) true false
     have q99 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C q4 13 rfl false
     have q102 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q13
     have q103 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q13)) q102
       (PV.chord_le X.toPV w y 0)
     have q105 := fun (q101 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q13) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q6 q13 true q103 q101 (PV.chord_nonneg X.toPV w y 0)
     have q106 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q13 C
     have q107 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q13 C)) q106 (Budget.two
       (toBudget h))
     have q109 := fun (q100 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q13 C true q107 q100 (Classical.byContradiction q105)
     have q110 := Iff.mpr q98 (Iff.mpr q99 (Classical.byContradiction q109))
     have q116 := fun (q88 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) => have q111 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q88 :); have q112 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q111) :);
       have q113 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q112 :);
       have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q113 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0) (Iff.mpr q94 q114) :)
     let q122 := PV.size X.toPV w y
     let q123 := DFunLike.coe (World.v w) (X.coord y (den X))
     have q124 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q122 q123
     have q126 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q123 q122
     have q127 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q123 q122)) q126 (@And.left _ _
       (@PV.le_size' _ w y _))
     have q128 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord y (den X))
     have q130 := fun (q125 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q122) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q123 q122 true q127 q125 (And.left q128)
     let q131 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q122 q123
     have q132 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q123 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q123) rfl true false
     have q133 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q131 q124 _ _ (Classical.byContradiction q130) (Iff.mpr q132 (And.left q128))
     have q134 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (PV.sup_aff X.toPV w y (den X))
     have q135 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q7) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q131) q134 q133
     let q138 := PV.size X.toPV w 0
     let q139 := DFunLike.coe (World.v w) (X.coord 0 (den X))
     have q140 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q139 q138
     have q141 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q139 q138)) q140 (@And.left _ _
       (@PV.le_size' _ w _ _))
     have q142 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord 0 (den X))
     have q144 := fun (q137 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q138) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q139 q138 true q141 q137 (And.left q142)
     let q145 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q138 q139
     have q146 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q138 q139
     have q147 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q139 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q139) rfl true false
     have q148 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q145 q146 _ _ (Classical.byContradiction q144) (Iff.mpr q147 (And.left q142))
     have q149 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (PV.sup_aff X.toPV w 0 (den X))
     have q150 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q10) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q145) q149 q148
     have q152 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11
     have q153 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11)) q152
       (PV.aff_sub_le _ w hn hn0)
     have q179 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) false false (PV.chord_nonneg X.toPV w y 0) q135
     have q216 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q10 C
     have q217 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 C)) q216 ha0
     have q224 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q7 q14
     have q225 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q14)) q224 ha
     have q241 := fun (q237 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) => have q238 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q237 :);
       have q239 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q238 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0) (Iff.mpr q94 q239) :)
     have q258 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 21
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)) 111 rfl rfl
     have q274 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
            Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q14)))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h => Real.log q16)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))))) }) 25
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) 111 rfl rfl
     have q293 := fun (q1 : (¬q2 < (C ^ 27)⁻¹ :)) => have q86 := (fun (q84 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q5 q2) => q1 (Iff.mpr q85 q84) :); have q87 := (@Iff.mp _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q2)) q83 (Classical.byContradiction q86) :);
       have q117 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 q2 false q87 q116 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q25 q117 :);
       have q119 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q82 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 4))) q118 :); have q161 := (fun
       (q120 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) => have q121 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q120 :);
       have q136 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q121 q135 :); have q151 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q136 q150 :);
       have q154 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q151 :); have q155 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q154 :);
       have q156 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q155 :); have q157 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q156) :); have q158 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q157 :);
       have q159 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q158 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q159) :) :); have q173 := (fun (q162 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) =>
       have q163 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q162 :); have q164 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8
       (@Eq.refl ℝ q8) false true (PV.chord_nonneg X.toPV w y 0) q163 :); have q165 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q164 q150 :);
       have q166 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q165 :); have q167 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q166 :);
       have q168 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q167 :); have q169 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q168) :); have q170 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q169 :);
       have q171 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q170 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q171) :) :); have q174 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 rfl q161 q173 :);
       have q175 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q174 :); have q176 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) false q175 :);
       have q177 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q17 _ _ _ q37 q176 :); have q189 := (fun (q178 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10) =>
       have q180 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q178 :); have q181 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q179 q180 :);
       have q182 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q181 :); have q183 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q182 :);
       have q184 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q183 :); have q185 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q184) :); have q186 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q185 :);
       have q187 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q186 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q187) :) :); have q190 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q8 q10 q11 (@Eq.refl ℝ q11) q174 q189 :);
       have q191 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q190 :); have q192 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11)) false q191 :);
       have q193 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q17 _ _ _ q44 q192 :); have q194 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 9)) q177
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 13)) q193 :); have q195 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q119 _ q194 :); have q203 := (fun
       (q196 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q197 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q196 :);
       have q198 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q197 :); have q199 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q198) :); have q200 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q199 :);
       have q201 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q200 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q201) :) :); have q204 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q11 false q153 q203 :); have q205 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q50 q204 :); have q215 := (fun
       (q206 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q10) => have q207 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q179 q206 :);
       have q208 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q207 :); have q209 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q208 :);
       have q210 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q209 :); have q211 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q210) :); have q212 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q211 :);
       have q213 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q212 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q213) :) :); have q218 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q10 C false q217 q215 :); have q219 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q65 q218 :);
       have q220 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 15))) q205
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 16))) q219 :); have q236 := (fun
       (q221 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) => have q222 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q221 :);
       have q223 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q222 (Classical.byContradiction q109) :); have q226 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q7 q14 true q225 q223 :);
       have q227 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 rfl false true (PV.chord_nonneg X.toPV w y 0) q226 :);
       have q228 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q227 q150 :); have q229 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q228 :);
       have q230 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q229 :); have q231 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q230 :); have q232 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q231) :);
       have q233 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q232 :);
       have q234 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q233 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q234) :) :); have q242 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q13 C q14 rfl q236 q241 :);
       have q243 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q242 :); have q244 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14)) false q243 :);
       have q245 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q17 _ _ _ q56 q244 :); have q256 := (fun (q246 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) =>
       have q247 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) false true (PV.chord_nonneg X.toPV w y 0) q246 :);
       have q248 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q247 q150 :); have q249 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q248 :);
       have q250 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q249 :); have q251 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q250 :); have q252 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q251) :);
       have q253 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q252 :);
       have q254 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q253 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q254) :) :); have q257 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q7 q14 false q225 q256 :); have q259 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q258 q257 :); have q272 := (fun
       (q260 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) => have q261 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q260 (Classical.byContradiction q109) :);
       have q262 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q7 q14 true q225 q261 :); have q263 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 rfl false true
       (PV.chord_nonneg X.toPV w y 0) q262 :); have q264 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q263 q150 :); have q265 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q264 :);
       have q266 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q265 :); have q267 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q266 :); have q268 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q267) :);
       have q269 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q268 :);
       have q270 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q269 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q270) :) :); have q273 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q13 C false q107 q272 :); have q275 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q274 q273 :);
       have q276 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 21))) q259
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 25))) q275 :); have q277 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 19)) q245 _ q276 :); have q278 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q220 _ q277 :);
       have q279 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q195 _ q278 :); have q290 := (fun (q280 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) =>
       have q281 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q280 q135 :); have q282 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q281 q150 :);
       have q283 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q153 q282 :); have q284 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q87 q283 :);
       have q285 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q110 q284 :); have q286 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q96 (Iff.mp q97 q285) :); have q287 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q95 q286 :);
       have q288 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q287 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q16 q6 false q93 (PV.chord_nonneg X.toPV w y 0)
       (Iff.mpr q94 q288) :) :); have q291 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q16 q6 false q93 q290 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 111, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4)
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log C) fun h => Real.log q5)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
               OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
               OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun h => Real.log q2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7) fun h =>
               OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
               (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) q9) fun h => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h =>
               Real.log q10) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q10)) (Real.log q11))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (fun h => Real.log q11) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
          (Real.log q11))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log C))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q13) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13)
          (Real.log C)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 21 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 19 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (Real.log q14))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 20 (fun h => Real.log q14) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7)
          (Real.log q14))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 23 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 22 (fun h => Real.log q15) fun h =>
          Real.log q16) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 24 (fun h => q17) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13)
          (Real.log C))))) }) true q17 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 24)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 24 _ 111 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 1)) 27)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 3)))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 4))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 8)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 10)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 5))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 18))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 20)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 18))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 7)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 22)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 1)) 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 22))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 3))))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 24)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 23))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 25)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 17)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 111 13)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 15)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 16)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 19))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 21))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 111 25))))))) q279 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 111 rfl rfl) q291 :)
     exact Classical.byContradiction q293)
  have ht : w.sup (p.eval y) < discRadius C := by
    have u := h.eval_sub_le y 0
    rw [eval_zero, sub_zero] at u
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.sup w (Params.eval p y)
     let q3 := discRadius C
     have q4 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
     let q5 := Real.log q2
     let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
     let q7 := World.sup w (PV.aff X.toPV y (den X) - PV.aff X.toPV 0 (den X))
     let q8 := Real.log q7
     let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) q8
     let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q6 q7
     let q11 := Real.log q10
     let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q11
     let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
     let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 27
     let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q14
     let q16 := Real.log q15
     let q17 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q16 q8
     let q18 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20
     let q19 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q18
     let q20 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 105) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q5) fun (h : Nat) => q5)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => Real.log q3) fun (h : Nat) => Real.log q6))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => Real.log C) fun
       (h : Nat) => q8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun
       (h : Nat) => q12) fun (h : Nat) => q11)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q11) fun (h : Nat) =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (fun (h : Nat) =>
       Real.log q13) fun (h : Nat) => Real.log q14)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 13) (fun (h : Nat) => q16) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 15) (fun (h : Nat) => q17) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16) (fun (h : Nat) => Real.log q18) fun (h : Nat) => Real.log q19)))))
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 3 (Real.log q6) 105 rfl rfl
     have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 4 (Real.log C) 105 rfl rfl
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q21 _ _ q22 _ _ q4
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q23
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 5 q8 105 rfl rfl
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 6 q9 105 rfl rfl
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q21 _ _ q25 _ _ q26 rfl
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q27
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 1 q5 105 rfl rfl
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 2 (Real.log q3) 105 rfl rfl
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q5
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 0 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q5) 105 rfl rfl
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q32 _ _ q29 _ _ q30 q31
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q28
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 8 q11 105 rfl rfl
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 q11
     have q37 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q11) 105 rfl rfl
     have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q37 _ _ q35 _ _ q29 q36
     have q39 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 10 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)) 105 rfl rfl
     have q40 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 11 (Real.log q13) 105 rfl rfl
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C)
     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q39 _ _ q22 _ _ q40 q41
     have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes OAI.NumberTheory.RankCircuits.Mist.kit q20 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 105 11)))) q42 5
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q43
     have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 7 q12 105 rfl rfl
     have q46 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q9 q11
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q20 q12 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 7)) q45 q11 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 105 8)) q35 q9 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 6)) q26 q46
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q20 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 105 6)))) q47
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q48 _ q44
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q49
     have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 12 (Real.log q14) 105 rfl rfl
     have q52 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 27
     have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q51 _ _ q22 _ _ q52
     have q54 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 13 q16 105 rfl rfl
     have q55 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 14 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 105 rfl rfl
     have q56 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q14
     have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q20 q16 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 13)) q54 (Real.log q14)
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 12)) q51 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 14)) q55 q56
     have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q20 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 105 14)))) q57
     have q59 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 15 q17 105 rfl rfl
     have q60 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q16 q8
     have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q59 _ _ q25 _ _ q54 q60
     have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q20 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 105 13)))) q61
     have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q58 _ q62
     have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q53 _ q63
     have q65 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 17 (Real.log q19) 105 rfl rfl
     have q66 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q20 16 (Real.log q18) 105 rfl rfl
     have q67 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q18
     have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q65 _ _ q66 _ _ q55 q67
     have q69 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (discRadius_eq C)
     have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q30 _ _ q65 q69
     have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q68 _ q70
     have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q20 _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q20 16 _ 105 rfl rfl) _ _ q22 1 20 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20))) _ q71
     have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q64 _ q72
     have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q73
     have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q17 _ q74
     have q76 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q2
     have q78 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
     let q83 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q15 q7
     have q84 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q7 q15
     have q85 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q15 q7
     have q87 := fun (q82 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q83) => have q86 := (@Iff.mpr _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q83) q85 q82 :); (Iff.mp q84 hd q86 :)
     have q88 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q14 q15 (@Eq.refl ℝ q15) true true
     have q89 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C q14 13 rfl true
     have q90 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q18 19 rfl
     have q91 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q18 q19 (@Eq.refl ℝ q19) false false
     have q92 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q18 q19 (@Eq.refl ℝ q19) true false
     have q93 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q18 10 rfl
     have q94 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (discRadius_eq C)
     have q100 := fun (q81 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q95 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q19) q94 q81 :);
       have q96 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q92 q93) q95 :); have q97 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q18)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 (Iff.mp q91 q96) :);
       have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q97 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q15 q7 false q87 (@World.sup_nonneg w _ (@Finite.of_fintype _ _) _) (Iff.mpr q88 (Iff.mpr q89 q98)) :)
     have q104 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q6 1 rfl
     have q108 := fun (q103 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) => have q105 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q104 q103 :);
       have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q105 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q15 q7 false q87 (@World.sup_nonneg w _ (@Finite.of_fintype _ _) _) (Iff.mpr q88 (Iff.mpr q89 q106)) :)
     have q110 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q6 1 rfl
     have q113 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q10
     have q114 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q10)) q113 u
     have q137 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) false Real.log_one
     have q138 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q20 true q17 false (Real.log q13) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 11)) q40 q137
     have q139 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times OAI.NumberTheory.RankCircuits.Mist.kit q20 true q17 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 11)) q138 5
     have q140 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
     have q141 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q13 C
     have q142 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q13 C)) q141 (Budget.one
       (toBudget h))
     have q143 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q13 C false q142 q140
     have q144 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q20 true q17 true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q13) (Real.log C))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 10)) q39 q143
     have q145 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 10))) q144 5
     have q146 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q20 true q17 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 11)) 5) q139
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 10))) 5) q145
     have q161 := fun (q1 : ¬q2 < q3) => have q79 := (fun (q77 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q3 q2) => q1 (Iff.mpr q78 q77) :); have q80 := (@Iff.mp _
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q2)) q76 (Classical.byContradiction q79) :);
       have q101 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q2 false q80 q100 :); have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q32 q101 :); have q122 := (fun
       (q109 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) => have q111 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q109 :);
       have q112 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q110 q111 :); have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q114 q112 :);
       have q116 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q2 true q80 q115 :); have q117 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q19) q94 q116 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q92 q93) q117 :); have q119 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q18) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 (Iff.mp q91 q118) :);
       have q120 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q119 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q15 q7 false q87 (@World.sup_nonneg w _
       (@Finite.of_fintype _ _) _) (Iff.mpr q88 (Iff.mpr q89 q120)) :) :); have q123 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q10 (@Eq.refl ℝ q10) q108 q122 :);
       have q124 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q123 :); have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 false q124 :);
       have q126 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q20 true q17 false q12 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 7)) q45 q125 :);
       have q127 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 0))) q102
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 7)) q126 :); have q128 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q75 _ q127 :); have q134 := (fun
       (q129 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q130 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q92 q93) (@Iff.mp _ _ q94
       (@OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q2 _ q80 q129)) :); have q131 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q18)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 (Iff.mp q91 q130) :);
       have q132 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q131 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q15 q7 false q87 (@World.sup_nonneg w _
       (@Finite.of_fintype _ _) _) (Iff.mpr q88 (Iff.mpr q89 q132)) :) :); have q135 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q10 false q114 q134 :);
       have q136 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q17 true _ _ q37 q135 :); have q147 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 9))) q136 _ q146 :); have q148 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q128 _ q147 :); have q158 := (fun
       (q149 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) => have q150 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q110 q149 :);
       have q151 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q10 true q114 q150 :); have q152 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q2 true q80 q151 :); have q153 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q19) q94 q152 :);
       have q154 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q92 q93) q153 :); have q155 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q18)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 (Iff.mp q91 q154) :);
       have q156 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q155 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q15 q7 false q87 (@World.sup_nonneg w _
       (@Finite.of_fintype _ _) _) (Iff.mpr q88 (Iff.mpr q89 q156)) :) :); have q159 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q15 q7 false q87 q158 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q20 true q17 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 15))
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 105 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 105 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 3)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 105 4)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 6)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 7))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 6))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 8)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 1)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 11)))) 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 12)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 4)) 27))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 14))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 105 13))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 16)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 105 4)) 20)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 105 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 14))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 105 17)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 0)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 9)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 11)) 5) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 105 10))) 5)))) q148 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q20 _ 105 rfl rfl) q159 :)
     exact Classical.byContradiction q161)
  exact ⟨_, ht, h.inverse hn (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := World.sup w (PV.aff X.toPV y (den X) - PV.aff X.toPV 0 (den X))
                                  let q3 := solveRadius C
                                  have q4 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 27)
                                  let q5 := Real.log q2
                                  let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 27)
                                  let q7 := Real.log q6
                                  let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q5
                                  let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
                                  let q10 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 161) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5)
                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun
                                    (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                    (nat_lit 1) (fun (h : Nat) => q5) fun (h : Nat) => Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) => Real.log
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 27))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun
                                    (h : Nat) => Real.log C) fun (h : Nat) => q7))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8)
                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => q8) fun (h : Nat) =>
                                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                    (nat_lit 9) (fun (h : Nat) => Real.log q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => Real.log
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5))) fun (h : Nat) => Real.log
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5)))))))
                                  have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 5 q7 161 rfl rfl
                                  have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 3 (Real.log
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 27)) 161 rfl rfl
                                  have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 6 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 161 rfl rfl
                                  have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q4
                                  have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q14
                                  have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 7 q8 161 rfl rfl
                                  have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 1 q5 161 rfl rfl
                                  have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 q5
                                  have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q10 q8 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 7)) q16 q5
                                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 1)) q17 q7 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 5)) q11 q18
                                  have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 5)))) q19
                                  have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q15 _ q20
                                  have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 4 (Real.log C) 161 rfl rfl
                                  have q23 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 27
                                  have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q12 _ _ q22 _ _ q23
                                  have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 2 (Real.log q3) 161 rfl rfl
                                  have q26 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) q5
                                  have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 0 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                    (Real.log q3) q5) 161 rfl rfl
                                  have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q27 _ _ q17 _ _ q25 q26
                                  have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q28 _ q24
                                  have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q21
                                  have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 8 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
                                    (Real.log C)) 161 rfl rfl
                                  have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 9 (Real.log q9) 161 rfl rfl
                                  have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9) (Real.log C)
                                  have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q10 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9)
                                    (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 8)) q31 (Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 4)) q22 (Real.log q9)
                                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 9)) q32 q33
                                  have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes OAI.NumberTheory.RankCircuits.Mist.kit q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 9)))) q34 22
                                  have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 10 (Real.log
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) 161 rfl rfl
                                  have q37 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5
                                  have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q36 _ _ q22 _ _ q37
                                  have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q38
                                  have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q35 _ q39
                                  have q41 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 11 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) 161 rfl rfl
                                  have q42 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)
                                  have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q41 _ _ q36 _ _ q13 q42
                                  have q44 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (solveRadius_eq C)
                                  have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q25 _ _ q41 q44
                                  have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ q45
                                  have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q46
                                  have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q47
                                  have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q48
                                  have q50 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q2
                                  have q52 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                                  let q57 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q2
                                  have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q6
                                  have q59 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q2
                                  have q61 := fun (q56 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q57) => have q60 := (@Iff.mpr _
                                    (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q57) q59 q56 :); (Iff.mp q58 hd q60 :)
                                  have q62 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q6) true true
                                  have q63 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 27) 13 rfl true
                                  have q64 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl true
                                  have q65 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                  have q66 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q65 true true
                                  have q67 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                                  have q71 := fun (q55 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q68 := (@Iff.mp
                                    (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q67 q55 :);
                                    have q69 := (Iff.mpr q62 (Iff.mpr q63 (Iff.mp q64 (Iff.mp q66 q68))) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q2 false q61 (@World.sup_nonneg w _ (@Finite.of_fintype _ _) _) q69 :)
                                  have q75 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q9) false Real.log_one
                                  have q76 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q32 q75
                                  have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times OAI.NumberTheory.RankCircuits.Mist.kit q10 true q8 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 9)) q76 22
                                  have q78 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                                  have q79 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q9 C
                                  have q80 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                    (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 C)) q79 (Budget.one (toBudget h))
                                  have q81 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q9 C false q80 q78
                                  have q82 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q31 q81
                                  have q83 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 8))) q82 22
                                  have q84 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q10 true q8 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                    (Nat.pow 161 9)) 22) q77 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 8))) 22) q83
                                  have q92 := fun (q1 : ¬q2 < q3) => have q53 := (fun (q51 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q3 q2) => q1 (Iff.mpr q52 q51) :); have q54 := (@Iff.mp _
                                    (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q2)) q50
                                    (Classical.byContradiction q53) :); have q72 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q2 false q54 q71 :);
                                    have q73 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q27 q72 :); have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q49
                                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 0))) q73 :); have q85 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q74 _ q84 :);
                                    have q89 := (fun (q86 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q87 := (Iff.mp q64 (@Iff.mp _ _ q66 (@Iff.mp _ _ q67
                                    (@OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q2 _ q54 q86))) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q6 q2 false q61 (@World.sup_nonneg w _ (@Finite.of_fintype _ _) _)
                                    (Iff.mpr q62 (Iff.mpr q63 q87)) :) :); have q90 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q6 q2 false q61 q89 :);
                                    (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q10 true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 7))
                                       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 161 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 1)))
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 3)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 4)) 27)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                       (Nat.pow 161 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 6)))))
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                       (Nat.pow 161 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 5)))))))
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 4)))
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 9)))) 22) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 10)) 1)
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 4)) 5)))))
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                       (Nat.pow 161 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 6))))
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 11))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 0))))
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 9)) 22)
                                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 161 8))) 22))) q85 0
                                       (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q10 _ 161 rfl rfl) q90 :)
                                  exact Classical.byContradiction q92)) (h.relax ht)⟩

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma add_chord_le (x : X) (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    X.chord w (x + p.disc w t) (x + p.disc w t') ≤ C ^ 11 * w.sup (t - t') :=
  (X.chord_add_left_le ..).trans (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := (slack X).toFun w
                                      let q3 := PV.chord X.toPV w (disc p w t) (disc p w t')
                                      let q4 := World.sup w (t - t')
                                      let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                                      let q6 := Real.log q5
                                      let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11) q4
                                      let q8 := Real.log q7
                                      let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
                                      let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10) q4
                                      have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 0 (Real.log q2) 57 rfl rfl
                                      have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 1 (Real.log q3) 57 rfl rfl
                                      have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 2
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) 57 rfl rfl
                                      have q14 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))
                                      have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14
                                      have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 3
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                        (Real.log q3)) q6) 57 rfl rfl
                                      have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 4 q6 57 rfl rfl
                                      have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                        (Real.log q3)) q6
                                      have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q13 q18
                                      have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q19
                                      have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q15 _ q20
                                      have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 5 (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) 57 rfl rfl
                                      have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 7 (Real.log q4) 57 rfl rfl
                                      have q24 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 8
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                        (Real.log q4)) 57 rfl rfl
                                      have q25 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))
                                      have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 q25
                                      have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q26
                                      have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 9
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) 57 rfl rfl
                                      have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 10 q8 57 rfl rfl
                                      have q30 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8
                                      have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q24 q30
                                      have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q31
                                      have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 57 rfl rfl) _ _
                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 57 rfl rfl) 1 11 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 11)) _ q32
                                      have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q33
                                      have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 57 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 57 rfl rfl) 1 10
                                        (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 10))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 57 rfl rfl) _ _ q23 _ _
                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 57 rfl rfl) rfl)
                                      have q36 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q6 q8
                                      have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 q9 57 rfl rfl) _ _ q29 _ _ q17 q36
                                      have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q37
                                      have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q35
                                      have q40 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) (Real.log q10)) 57 rfl rfl
                                      have q41 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 15 (Real.log q10) 57 rfl rfl
                                      have q42 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 13
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                        (Real.log q4)) 57 rfl rfl
                                      have q43 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) (Real.log q10)
                                      have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q43
                                      have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q44
                                      have q46 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 16
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q10)) 57 rfl rfl
                                      have q47 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q10)
                                      have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q46 _ _ q41 _ _ q12 q47
                                      have q49 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)
                                      have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 17 _ 57 rfl rfl) _ _
                                        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 57 rfl rfl) _ _ q11 q49
                                      have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q48 _ q50
                                      have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q45 _ q51
                                      have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q52
                                      have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q53
                                      have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q54
                                      have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
                                      have q62 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 C
                                      have q63 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 C)) q62 (Budget.slack (toBudget h))
                                      have q64 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11) 5 rfl true
                                      have q67 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q2
                                      have q68 := @Iff.mp (1 ≤ q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q2)) q67 (Slack.one_le
                                        (slack X) w)
                                      have q71 := fun (q61 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) => have q65 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q61 :);
                                        have q66 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 C true q63 (Iff.mp q64 q65) :); have q69 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                                        (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q2 true q68 q66 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q69 :)
                                      have q72 := @Finite.of_fintype (Fin (g X)) (Fin.fintype (g X))
                                      have q73 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (Classical.byContradiction q71) (@World.sup_nonneg w _ q72 (t - t'))
                                      have q81 := PV.chord_nonneg X.toPV w (disc p w t) (disc p w t')
                                      have q82 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10) 9 rfl
                                      have q83 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11) 10 rfl
                                      have q88 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q10
                                      have q89 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q10)) q88 (chord_le h ht ht')
                                      have q97 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10) 5 rfl
                                      have q136 := fun (q133 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q134 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                                        (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q2 true q68 q133 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q134 :)
                                      have q137 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 C false q63 q136
                                      have q138 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                        ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                             fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                             OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                             (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                             (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                             (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
                                        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) fun h => q8)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4))
                                        (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                        (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) 17
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) 57 rfl rfl
                                      have q139 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q138 q137
                                      have q149 := fun (q1 : (¬q2 * q3 ≤ C ^ 11 * q4 :)) => have q60 := (fun (q57 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7)) => have q59 := (@Iff.mpr _
                                        (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7)) q58 q57 :);
                                        (q1 q59 :) :); have q76 := (fun (q56 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) =>
                                        have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q56 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q60 q73 q74 :) :);
                                        have q77 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q76 :); have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                        (Real.log q3)) q6) false q77 :); have q79 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 q78 :); have q95 := (fun
                                        (q80 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) =>
                                        have q84 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q83 q80 :);
                                        have q85 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q82 q84 :);
                                        have q86 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q85 :); have q87 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q86 (@World.sup_nonneg w _ q72
                                        (t - t')) :); have q90 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q10 true q89 q87 :);
                                        have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 q81 q90 :);
                                        have q92 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q3 q5 rfl q91 :);
                                        have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q92 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q60 q73 q93 :) :);
                                        have q105 := (fun (q96 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
                                        have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q96 :);
                                        have q99 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q97 q98 :); have q100 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q10 true q89 q99 :);
                                        have q101 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 q81 q100 :);
                                        have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q3 q5 rfl q101 :);
                                        have q103 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q102 :);
                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q60 q73 q103 :) :); have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q95 q105 :);
                                        have q107 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q106 :); have q108 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)) q8) true q107 :);
                                        have q109 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q108 :); have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 3)) q79 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 9))) q109 :);
                                        have q111 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q55 _ q110 :); have q120 := (fun
                                        (q112 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) =>
                                        have q113 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q112 :); have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q113 (@World.sup_nonneg w _ q72
                                        (t - t')) :); have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q10 true q89 q114 :);
                                        have q116 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 q81 q115 :);
                                        have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q3 q5 rfl q116 :);
                                        have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q117 :);
                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q60 q73 q118 :) :); have q121 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q120 q105 :);
                                        have q122 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q121 :); have q123 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) (Real.log q10)) false q122 :);
                                        have q124 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q40 q123 :); have q130 := (fun
                                        (q125 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) =>
                                        have q126 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 q81 q125 :);
                                        have q127 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q3 q5 rfl q126 :);
                                        have q128 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q127 :);
                                        (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q5 q7 false q60 q73 q128 :) :); have q131 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q10 false q89 q130 :);
                                        have q132 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q46 q131 :); have q140 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 16))) q132 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 17))) q139 :); have q141 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                        (Nat.pow 57 14)) q124 _ q140 :); have q142 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q111 _ q141 :); have q146 := (fun
                                        (q143 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) => have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q73 q143 :);
                                        (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q95 q105 q144 :) :); have q147 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q5 q7 false q60 q146 :);
                                        (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                                           ({ base := 57, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2)
                                                fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) fun h =>
                                                OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
                                                (Real.log q3)) q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                (fun h => q6) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7
                                                (fun h => Real.log q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11)) (Real.log q4)))))
                                                (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11))
                                           (Real.log q4)) q8) fun h => q8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => q9) fun h => Real.log
                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10)) (Real.log q4)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 10))
                                           (Real.log q4)) (Real.log q10)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h => Real.log q10)
                                           (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
                                           (Real.log q10)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C))))) }) true q9 true
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 11)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 57 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 0))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 2))))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                           (Nat.pow 57 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 2))))))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                           (Nat.pow 57 5)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 6)) 11)))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                           (Nat.pow 57 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 4)))))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 12)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 6)) 10)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 13)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 14))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 13)))))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                           (Nat.pow 57 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 1))))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 17))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 0))))))))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 9))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 14))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 16)))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 57 17)))))) q142 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 57 rfl rfl) q147 :)
                                      exact Classical.byContradiction q149))

lemma le_add_chord (x : X) (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    w.sup (t - t') ≤ C ^ 7 * X.chord w (x + p.disc w t) (x + p.disc w t') := by
  have u := X.chord_add_left_le w (-x) (x + p.disc w t) (x + p.disc w t')
  simp only [neg_add_cancel_left] at u
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.sup w (t - t')
   let q3 := PV.chord X.toPV w (x + disc p w t) (x + disc p w t')
   let q4 := Real.log q3
   let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7) q3
   let q6 := Real.log q5
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q6
   let q8 := (slack X).toFun w
   let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q8 q3
   let q10 := PV.chord X.toPV w (disc p w t) (disc p w t')
   let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6) q10
   have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 0 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) 53 rfl rfl
   have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 2 q4 53 rfl rfl
   have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) 53 rfl rfl
   have q15 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4)
   have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15
   have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q16
   have q18 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6) 53 rfl rfl
   have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 5 q6 53 rfl rfl
   have q20 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6
   have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q14 q20
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ q21
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 53 rfl rfl) 1 7 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 7)) _ q22
   have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 53 rfl rfl) _ _ q13 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 53 rfl rfl) rfl
   have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 10 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) 53 rfl rfl
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 11 (Real.log q9) 53 rfl rfl
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) 53 rfl rfl
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q28
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q29
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q30
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q6
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 q7 53 rfl rfl) _ _ q19 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 53 rfl rfl) q32
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q33
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q31
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q35
   have q37 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 6
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 14 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) 53 rfl rfl
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 1 (Real.log C) 53 rfl rfl
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q38 _ _ q39 _ _ q37
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q40
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q38 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 53 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 53 rfl rfl) rfl
   have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ q42
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 12 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10)
     (Real.log q9)) 53 rfl rfl
   have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 13 (Real.log q10) 53 rfl rfl
   have q46 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9)
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q44 _ _ q26 _ _ q45 q46
   have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q43
   have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 16 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) 53 rfl rfl
   have q50 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 17 (Real.log q11) 53 rfl rfl
   have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 15 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) 53 rfl rfl
   have q52 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)
   have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q49 _ _ q50 _ _ q51 q52
   have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q53
   have q55 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 18 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
     (Real.log q11)) 53 rfl rfl
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 7 (Real.log q2) 53 rfl rfl
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q55 _ _ q50 _ _ q56 q57
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C)
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 19 _ 53 rfl rfl) _ _ q39 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 53 rfl rfl) q59
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q58 _ q60
   have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q54 _ q61
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q48 _ q62
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q63
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q64
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q5
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q8 C
   have q73 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 C)) q72 (Budget.slack (toBudget h))
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7) 3 rfl true
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q8
   have q78 := @Iff.mp (1 ≤ q8) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q8)) q77 (Slack.one_le (slack X) w)
   have q81 := fun (q71 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) =>
     have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q71 :); have q76 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q8 C true q73 (Iff.mp q74 q75) :);
     have q79 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q8 true q78 q76 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q79 :)
   have q82 := PV.chord_nonneg X.toPV w (x + disc p w t) (x + disc p w t')
   have q83 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (Classical.byContradiction q81) q82
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6) 5 rfl
   have q85 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7) 6 rfl
   have q89 := PV.chord_nonneg X.toPV w (disc p w t) (disc p w t')
   have q91 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11
   have q92 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11)) q91 (le_chord h ht ht')
   have q97 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6) 3 rfl
   have q100 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q10 q9
   have q101 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q9)) q100 u
   have q150 := fun (q147 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q8) => have q148 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q8 true q78 q147 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q148 :)
   have q151 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q8 C false q73 q150
   have q152 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
     ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) 19 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
     (Real.log C)) 53 rfl rfl
   have q153 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q152 q151
   have q166 := fun (q1 : (¬q2 ≤ C ^ 7 * q3 :)) => have q70 := (fun (q67 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q5)) => have q69 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q5)) q68 q67 :); (q1 q69 :) :); have q95 := (fun (q66 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) => have q86 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q85 q66 :); have q87 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q84 q86 :); have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q87 :);
     have q90 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q88 q89 :); have q93 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q92 q90 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q70 q83 q93 :) :); have q106 := (fun (q96 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) =>
     have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q8 q3 q9 rfl q96 :);
     have q99 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q9 true q98 :); have q102 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q10 q9 true q101 q99 :);
     have q103 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q97 q102 :); have q104 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q92 q103 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q70 q83 q104 :) :); have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q95 q106 :);
     have q108 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q107 :); have q109 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6) true q108 :); have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q109 :); have q117 := (fun
     (q111 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) => have q112 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q9 true q111 :);
     have q113 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q10 q9 true q101 q112 :); have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false true q97 q113 :);
     have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q92 q114 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q70 q83 q115 :) :);
     have q118 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q117 :); have q119 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) false q118 :);
     have q120 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 q119 :); have q121 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 4))) q110 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 10)) q120 :); have q122 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q65 _ q121 :);
     have q127 := (fun (q123 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q10) => have q124 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q97 q123 :);
     have q125 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q92 q124 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q70 q83 q125 :) :);
     have q128 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q10 q9 false q101 q127 :); have q129 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q44 q128 :); have q135 := (fun
     (q130 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) =>
     have q131 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q130 :); have q132 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false q131 q89 :);
     have q133 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q92 q132 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q70 q83 q133 :) :); have q141 := (fun
     (q136 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10) => have q137 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q136 :);
     have q138 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q97 q137 :); have q139 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q92 q138 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q70 q83 q139 :) :); have q142 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q135 q141 :);
     have q143 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q142 :); have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) false q143 :); have q145 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q49 q144 :);
     have q146 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 12))) q129 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 53 16)) q145 :); have q154 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q5 false q70 q83 :); have q155 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q11 false q92 q154 :);
     have q156 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q55 q155 :); have q157 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 18))) q156 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 19))) q153 :);
     have q158 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q146 _ q157 :); have q159 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q122 _ q158 :); have q163 := (fun
     (q160 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) => have q161 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q83 q160 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz _ _ _ _ rfl q95 q106 q161 :) :); have q164 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q2 q5 false q70 q163 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
        ({ base := 53, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log
             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => q4)
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
             (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 7)) q4) q6)))
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q6) fun h => q7)
             (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log q8) fun h =>
             OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) q4) (Real.log q9)) fun h => Real.log q9)
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q9))
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q10) fun h => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))))
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
        (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)) (Real.log q10)) (Real.log q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log q11)
        (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q11)) fun h =>
        OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))))) }) true q7 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 6))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 53 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 1)) 7)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 3)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 5)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 9)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 9)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 13)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 14)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 1)) 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 53 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 15)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 17)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 15))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 18)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 19))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 8)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 10)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 16)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 53 19)))))) q159 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 53 rfl rfl) q164 :)
   exact Classical.byContradiction q166)

lemma add_surj {x y} (hy : X.chord w y x < discRadius C ^ 2) :
    ∃ t, w.sup t < discRadius C ∧ x + p.disc w t = y := by
  obtain ⟨t, ht, e⟩ := h.surj (y := y - x) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 qi3
                                                let q2 := PV.chord X.toPV w (y - x) 0
                                                have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 30
                                                let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 30
                                                let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4
                                                let q6 := (slack X).toFun w
                                                let q7 := PV.chord X.toPV w y x
                                                let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q6 q7
                                                let q9 := discRadius C
                                                let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q9 2
                                                let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q7)
                                                let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20
                                                let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q12
                                                have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 0 (Real.log q4) 195 rfl rfl
                                                have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 1 (Real.log C) 195 rfl rfl
                                                have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ q3
                                                have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q16
                                                have q18 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4
                                                have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 195 rfl rfl) _ _ q14 _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 195 rfl rfl) q18
                                                have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 4 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) 195 rfl rfl
                                                have q21 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 5 (Real.log q2) 195 rfl rfl
                                                have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 2 (Real.log q5) 195 rfl rfl
                                                have q23 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)
                                                have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23
                                                have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q19 _ q24
                                                have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ q25
                                                have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) 195 rfl rfl
                                                have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 10 (Real.log q8) 195 rfl rfl
                                                have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 8 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) 195 rfl rfl
                                                have q30 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                  (Real.log q6) (Real.log q7)) (Real.log q8)
                                                have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 q30
                                                have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q31
                                                have q33 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8)) 195 rfl rfl
                                                have q34 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8)
                                                have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q33 _ _ q28 _ _ q21 q34
                                                have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q32 _ q35
                                                have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 195 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 195 rfl rfl) _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 195 rfl rfl) rfl) _ q36
                                                have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q26 _ q37
                                                have q39 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q7)
                                                have q40 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 14 q11 195 rfl rfl
                                                have q41 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 7 (Real.log q7) 195 rfl rfl
                                                have q42 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 12 (Real.log q10) 195 rfl rfl
                                                have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q39
                                                have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q43
                                                have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)
                                                have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 15 _ 195 rfl rfl) _ _ q15 _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 195 rfl rfl) q45
                                                have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q46 10
                                                have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q47
                                                have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 195 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 195 rfl rfl) 1 2
                                                  (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q9 2))) _ q48
                                                have q50 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log q6)
                                                have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 16 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (Real.log q6)) 195 rfl rfl
                                                have q52 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 6 (Real.log q6) 195 rfl rfl
                                                have q53 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 17 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) 195 rfl rfl
                                                have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q52 _ _ q53 q50
                                                have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q54 9
                                                have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 18 _ 195 rfl rfl) _ _ q15 1 20 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20)) 2
                                                have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q56
                                                have q58 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q12
                                                have q59 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 19 (Real.log q13) 195 rfl rfl
                                                have q60 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 18 (Real.log q12) 195 rfl rfl
                                                have q61 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 195 rfl rfl
                                                have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q59 _ _ q60 _ _ q61 q58
                                                have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q62
                                                have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q63 2
                                                have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 13 _ 195 rfl rfl) _ _ q59 (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q9 q13 (@discRadius_eq C)))
                                                have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q65 2
                                                have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q64 _ q66
                                                have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q57 _ q67
                                                have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ q68
                                                have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q69
                                                have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q11 _ q70
                                                have q72 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                have q73 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q72
                                                have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q61 q73
                                                have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q71 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 3))) q74
                                                have q76 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q2
                                                have q78 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q5
                                                have q83 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q7 q10
                                                have q84 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q10 q7
                                                have q86 := fun (q82 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q7)) => have q85 := (@Iff.mpr _
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q7)) q84 q82 :); (Iff.mp q83 hy q85 :)
                                                have q87 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q9 q10 1 rfl
                                                have q88 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (discRadius_eq C)
                                                have q89 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q12 q13 (@Eq.refl ℝ q13) true true
                                                have q90 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q12 19 rfl
                                                have q91 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q4 29 rfl
                                                have q92 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 (@Eq.refl ℝ q5) false false
                                                have q93 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q5 (@Eq.refl ℝ q5) true false
                                                have q94 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q4 15 rfl
                                                have q100 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (discRadius_eq C)
                                                have q101 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q12 q13 (@Eq.refl ℝ q13) true false
                                                have q102 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q12 10 rfl
                                                have q103 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q13) q100 (Iff.mpr q101 q102)
                                                have q108 := fun (q81 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) => have q95 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _
                                                  (Iff.mpr q93 q94) q81 :); have q96 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q91 (Iff.mp q92 q95) :); have q97 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 q96 :);
                                                  have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q97 :); have q99 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 (Iff.mpr q89 q98) :);
                                                  have q104 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q103 q99 :); have q105 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) q87 q104 :);
                                                  have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q105 :);
                                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q10 q7 false q86 (PV.chord_nonneg X.toPV w y x) q106 :)
                                                have q114 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q8
                                                have q115 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q8)) q114 (@chord_sub_zero_le _ w qi1 qi2 qi3 y x)
                                                have q192 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 C
                                                have q193 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 C)) q192 (Budget.slack (toBudget h))
                                                have q195 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                       Real.log q4) fun h => Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                       fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                       Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                  (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                  Real.log q12) fun h => Real.log q13)))) }) 15 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) 195 rfl rfl
                                                have q199 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                                                have q200 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q6
                                                have q201 := @Iff.mp (1 ≤ q6) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q6)) q200
                                                  (Slack.one_le (slack X) w)
                                                have q202 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q6 false q201 q199
                                                have q203 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q51 q202
                                                have q204 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 16))) q203 9
                                                have q205 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) false Real.log_one
                                                have q206 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q53 q205
                                                have q207 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 17)) q206 9
                                                have q208 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q207 _ q204
                                                have q227 := fun (q1 : (¬q2 < (C ^ 30)⁻¹ :)) => have q79 := (fun (q77 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q5 q2) => q1 (Iff.mpr q78 q77) :);
                                                  have q80 := (@Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q2)) q76 (Classical.byContradiction q79) :);
                                                  have q109 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 q2 false q80 q108 :); have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q20 q109 :);
                                                  have q127 := (fun (q111 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
                                                  have q112 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q111 :);
                                                  have q113 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) true false q112 (PV.chord_nonneg X.toPV w y x) :);
                                                  have q116 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q8 true q115 q113 :); have q117 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q80 q116 :);
                                                  have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q93 q94) q117 :); have q119 := (@Iff.mp
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q91 (Iff.mp q92 q118) :); have q120 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 q119 :);
                                                  have q121 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q120 :); have q122 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 (Iff.mpr q89 q121) :);
                                                  have q123 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q103 q122 :); have q124 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) q87 q123 :);
                                                  have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q124 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q10 q7 false q86
                                                  (PV.chord_nonneg X.toPV w y x) q125 :) :); have q143 := (fun (q129 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q6) =>
                                                  have q130 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q129 :);
                                                  have q131 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 rfl true false q130 (PV.chord_nonneg X.toPV w y x) :);
                                                  have q132 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q8 true q115 q131 :); have q133 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q80 q132 :);
                                                  have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q93 q94) q133 :); have q135 := (@Iff.mp
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q91 (Iff.mp q92 q134) :); have q136 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 q135 :);
                                                  have q137 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q136 :); have q138 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 (Iff.mpr q89 q137) :);
                                                  have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q103 q138 :); have q140 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) q87 q139 :);
                                                  have q141 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q140 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q10 q7 false q86
                                                  (PV.chord_nonneg X.toPV w y x) q141 :) :); have q157 := (fun (q128 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) =>
                                                  have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q128 :);
                                                  have q145 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q143) q144 :);
                                                  have q146 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q8 true q115 q145 :); have q147 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q80 q146 :);
                                                  have q148 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q93 q94) q147 :); have q149 := (@Iff.mp
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q91 (Iff.mp q92 q148) :); have q150 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 q149 :);
                                                  have q151 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q150 :); have q152 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 (Iff.mpr q89 q151) :);
                                                  have q153 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q103 q152 :); have q154 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) q87 q153 :);
                                                  have q155 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q154 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q10 q7 false q86
                                                  (PV.chord_nonneg X.toPV w y x) q155 :) :); have q158 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 rfl q127 q157 :);
                                                  have q159 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q158 :); have q160 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6)
                                                  (Real.log q7)) (Real.log q8)) false q159 :); have q161 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q27 q160 :);
                                                  have q162 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 4))) q110
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 9)) q161 :); have q163 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q75 _ q162 :); have q175 := (fun
                                                  (q164 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
                                                  have q165 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q80 q164 :); have q166 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q93 q94) q165 :);
                                                  have q167 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q91 (Iff.mp q92 q166) :); have q168 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 q167 :);
                                                  have q169 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q168 :); have q170 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 (Iff.mpr q89 q169) :);
                                                  have q171 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q103 q170 :); have q172 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) q87 q171 :);
                                                  have q173 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q172 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q10 q7 false q86
                                                  (PV.chord_nonneg X.toPV w y x) q173 :) :); have q176 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q8 false q115 q175 :);
                                                  have q177 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q33 q176 :); have q191 := (fun
                                                  (q178 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) =>
                                                  have q179 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) true false q178 (PV.chord_nonneg X.toPV w y x) :);
                                                  have q180 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q8 true q115 q179 :); have q181 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q80 q180 :);
                                                  have q182 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q93 q94) q181 :); have q183 := (@Iff.mp
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q91 (Iff.mp q92 q182) :); have q184 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 q183 :);
                                                  have q185 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q184 :); have q186 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 (Iff.mpr q89 q185) :);
                                                  have q187 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q103 q186 :); have q188 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) q87 q187 :);
                                                  have q189 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q188 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q10 q7 false q86
                                                  (PV.chord_nonneg X.toPV w y x) q189 :) :); have q194 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q6 C false q193 q191 :);
                                                  have q196 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q195 q194 :); have q197 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 15))) q196 10 :);
                                                  have q198 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                  (Nat.pow 195 11))) q177 _ q197 :); have q209 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q198 _ q208 :);
                                                  have q210 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q163 _ q209 :); have q224 := (fun
                                                  (q211 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) => have q212 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q8 rfl _ _
                                                  (Classical.byContradiction q143) q211 :); have q213 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q8 true q115 q212 :);
                                                  have q214 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q80 q213 :); have q215 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q93 q94) q214 :);
                                                  have q216 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q91 (Iff.mp q92 q215) :); have q217 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q90 q216 :);
                                                  have q218 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q217 :); have q219 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) q88 (Iff.mpr q89 q218) :);
                                                  have q220 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q103 q219 :); have q221 := (@Iff.mpr
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) q87 q220 :);
                                                  have q222 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q10 true q221 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q10 q7 false q86
                                                  (PV.chord_nonneg X.toPV w y x) q222 :) :); have q225 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q10 q7 false q86 q224 :);
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                                                     ({ base := 195, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) fun h => Real.log C)
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => Real.log q5)
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                                          fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2))))
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
                                                          Real.log q2) fun h => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q7)
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
                                                          (Real.log q6) (Real.log q7)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                          (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))))
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 14 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11
                                                     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10 (fun h => Real.log q8) fun h =>
                                                     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q8))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (fun h => Real.log q10)
                                                     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => Real.log q9) fun h => q11)))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 16 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 15 (fun h =>
                                                     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun h =>
                                                     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
                                                     (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 17 (fun h => Real.log
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 18 (fun h =>
                                                     Real.log q12) fun h => Real.log q13)))) }) true q11 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 14))
                                                     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 195 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 1)) 30)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 2))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 3))))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 4))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 2))))))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 8)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 9))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 8)))))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 11))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 5)))))))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 12)) 1)
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 13)) 2))))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 7)))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 15))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 6)))) 10)))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 16))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 17)))) 9)
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 18)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 1)) 20))) 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 3))))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 19))))) 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                     (Nat.pow 195 3)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 4)))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 9)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 15))) 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 17)) 9) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 195 16))) 9)))) q210 0
                                                     (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 195 rfl rfl) q225 :)
                                                exact Classical.byContradiction q227))
  exact ⟨t, ht, by rw [e, add_sub_cancel]⟩

lemma add_small (x : X) (ht : w.sup t < discRadius C) :
    X.chord w x (x + p.disc w t) < (w.loss 2)⁻¹ := by
  have u := h.add_chord_le (t' := 0) x ht (by simpa using h.disc_pos)
  rw [h.zero, add_zero, sub_zero, X.chord_comm] at u
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := x + disc p w t
   let q3 := PV.chord X.toPV w x q2
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := World.loss w 2
   let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5
   let q7 := Real.log q6
   let q8 := Real.log q5
   let q9 := Real.log q3
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
   let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log q10)
   let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 11
   let q13 := World.sup w t
   let q14 := Real.log q13
   let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q12 q13
   let q16 := Real.log q15
   let q17 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) q14) q16
   let q18 := discRadius C
   let q19 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q18) q14
   let q20 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)
   let q21 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 137) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => q7) fun (h : Nat) => q8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun
     (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9) fun (h : Nat) => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q8) fun (h : Nat) => q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => Real.log q10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun
     (h : Nat) => Real.log q12) fun (h : Nat) => Real.log C)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => q14) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
     (Real.log q12) q14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => q17) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13)
     (fun (h : Nat) => q16) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q16))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) => q19) fun (h : Nat) => Real.log q18) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 17) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18) (fun
     (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 20))) fun (h : Nat) => Real.log q20)))))
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q8) 137 rfl rfl
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 1 q8 137 rfl rfl
   have q24 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 4 q9 137 rfl rfl
   have q25 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q9 q8
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 q25
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 6 q11 137 rfl rfl
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 7 (Real.log q10) 137 rfl rfl
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log q10)
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q23 q29
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q30 2
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q26 _ q31
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 0 q7 137 rfl rfl
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 137 rfl rfl
   have q35 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q5
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q33 _ _ q23 _ _ q34 q35
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q7 q9
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9) 137 rfl rfl
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q38 _ _ q24 _ _ q33 q37
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q39
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q32
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q11 _ q41
   have q43 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q43
   have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q34 q44
   have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q42 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 2)) q45
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 q3
   have q49 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q3 q6
   have q53 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)
   have q55 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 15 q19 137 rfl rfl
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q21 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q21 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 8 _ 137 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 9 _ 137 rfl rfl) 1 11 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 11)))
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q56
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 12 q17 137 rfl rfl
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 13 q16 137 rfl rfl
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 11 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) q14) 137 rfl rfl
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) q14) q16
   have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 q61
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q62
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q9 q16
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 14 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q16) 137 rfl rfl
   have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q65 _ _ q59 _ _ q24 q64
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q63 _ q66
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q21 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 8 _ 137 rfl rfl) q14 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 10 q14 137 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 11 _ 137 rfl rfl) rfl) _ q67
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q57 _ q68
   have q70 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 9 (Real.log C) 137 rfl rfl
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log C)
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 17 _ 137 rfl rfl) _ _ q70 _ _ q23 q71
   have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q72 9
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q21 _ q30) 8
   have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q73 _ q74
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 10 q14 137 rfl rfl
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 16 (Real.log q18) 137 rfl rfl
   have q78 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q18) q14
   have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q55 _ _ q76 _ _ q77 q78
   have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q79
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q80 _ q75
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 18 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) 137 rfl rfl
   have q83 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q82 _ _ q70 _ _ q83
   have q85 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q21 19 (Real.log q20) 137 rfl rfl
   have q86 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (discRadius_eq C)
   have q87 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q77 _ _ q85 q86
   have q88 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q87
   have q89 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q21 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q21 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 19 _ 137 rfl rfl) _ _ q82 _ _ q34 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q88
   have q90 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q84 _ q89
   have q91 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q81 _ q90
   have q92 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q69 _ q91
   have q93 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q19 _ q92
   have q95 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q10
   have q99 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
   have q100 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 rfl true true
   have q107 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q13 q18
   have q108 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q18 q13
   have q110 := fun (q106 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q18 q13)) => have q109 := (@Iff.mpr _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q18 q13)) q108 q106 :); (Iff.mp q107 ht q109 :)
   have q111 := @Finite.of_fintype (Fin (g X)) (Fin.fintype (g X))
   have q112 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (discRadius_eq C)
   have q113 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q20) true true
   have q114 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 19 rfl
   have q115 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q12 10 rfl
   have q121 := fun (q105 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12) => have q116 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q115 q105 :); have q117 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q114 q116 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q117 :); have q119 := (@Iff.mpr
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q18) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q20) q112 (Iff.mpr q113 q118) :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q18 q13 false q110 (@World.sup_nonneg w _ q111 t) q119 :)
   have q123 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C q12 5 rfl false
   have q126 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q5
   have q127 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q5)) q126
     (PV.chord_le X.toPV w x q2)
   have q129 := fun (q125 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q5) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q3 q5 true q127 q125 (PV.chord_nonneg X.toPV w x q2)
   have q130 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 C
   have q131 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 C)) q130 (Budget.two (toBudget h))
   have q133 := fun (q124 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 C true q131 q124 (Classical.byContradiction q129)
   have q136 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q15
   have q137 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q15)) q136 u
   have q159 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) false Real.log_one
   have q160 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q28 q159
   have q161 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7)) q160 8
   have q180 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 0
   have q191 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) true Real.log_one
   have q192 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q28 q191
   have q193 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7))) q192 2
   have q234 := fun (q1 : ¬q3 < q5⁻¹) => have q50 := (fun (q48 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q6 q3) => q1 (Iff.mpr q49 q48) :); have q51 := (@Iff.mp _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 q3)) q47 (Classical.byContradiction q50) :);
     have q177 := (fun (q54 : ¬(q5 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q96 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q54) :); have q97 := (@Iff.mp (q5 = 1)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q10)) q95 q96 :);
     have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q97 :); have q102 := (fun (q94 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) =>
     OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q10 false q98 q99 (Iff.mp q100 q94) :); have q103 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q6 q3 false q51 q102 :);
     have q104 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q38 q103 :); have q141 := (fun (q122 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) =>
     have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q122 :); have q135 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q123
     (Classical.byContradiction q133)) q134 :); have q138 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q15 true q137 q135 :); have q139 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 q3 true q51 q138 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q10 false q98 q99 (Iff.mp q100 q139) :) :); have q142 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q12 q13 q15
     (@Eq.refl ℝ q15) q121 q141 :); have q143 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q142 :); have q144 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q17 false q143 :);
     have q145 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q58 q144 :); have q146 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3))) q104 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 12)) q145 :); have q147 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q93 _ q146 :);
     have q151 := (fun (q148 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q149 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 q3 true q51 q148 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q10 false q98 q99 (Iff.mp q100 q149) :) :); have q152 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q15 false q137 q151 :);
     have q153 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q65 q152 :); have q154 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q10 false q98 q99 :);
     have q155 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 C false q131 q154 :); have q156 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 17 _ 137 rfl rfl) q155 :); have q157 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 17))) q156 9 :); have q158 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 14))) q153 _ q157 :); have q162 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q97 :);
     have q163 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q11 false q162 :); have q164 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q27 q163 :);
     have q165 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6)) q164 8 :); have q166 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q161 _ q165 :);
     have q167 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q158 _ q166 :); have q168 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q147 _ q167 :); have q174 := (fun
     (q169 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) => have q170 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q123
     (Classical.byContradiction q133)) q169 :); have q171 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q15 true q137 q170 :); have q172 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 q3 true q51 q171 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 q10 false q98 q99 (Iff.mp q100 q172) :) :); have q175 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q18 q13 false q110 q174 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q21 true q19 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 15)) q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 1)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 0)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 8)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 137 9)) 11)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 8))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 12))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 10)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 16))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 9)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 1)))) 9) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 1))))) 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 18)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 9)) 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 16))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 19))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 17))) 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7)) 8)
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6)) 8)))) q168 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q21 _ 137 rfl rfl) q175 :) :); have q178 := (@Iff.mp
     (q5 = 2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5
     (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) q53 (And.left (Classical.byContradiction q177)) :); have q179 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q178 :); have q182 := (fun
     (q52 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q179 q180
     (@Iff.mp _ _ q100 q52) :); have q183 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q6 q3 false q51 q182 :); have q184 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q38 q183 :); have q188 := (fun
     (q185 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q186 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 q3 true q51 q185 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q179 q180 (Iff.mp q100 q186) :) :); have q189 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q5 false q127 q188 :);
     have q190 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q22 q189 :); have q194 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 5))) q190 _ q193 :); have q195 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3))) q184 _ q194 :); have q196 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q46 _ q195 :); have q204 := (fun
     (q198 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) => have q199 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q198 :);
     have q200 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q123 (Classical.byContradiction q133)) q199 :); have q201 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q15 true q137 q200 :);
     have q202 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 q3 true q51 q201 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q179 q180 (Iff.mp q100 q202) :) :);
     have q205 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q12 q13 q15 (@Eq.refl ℝ q15) q121 q204 :); have q206 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q205 :);
     have q207 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q17 false q206 :); have q208 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q58 q207 :);
     have q209 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q38 q183 :); have q210 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3))) q209 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 12)) q208 :); have q211 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q93 _ q210 :);
     have q212 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q179 q180 :); have q213 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 C false q131 q212 :);
     have q214 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q21 17 _ 137 rfl rfl) q213 :); have q215 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 17))) q214 9 :); have q216 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q15 false q137 q188 :);
     have q217 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q65 q216 :); have q218 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 14))) q217 _ q215 :); have q229 := (fun (q224 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q13) =>
     have q225 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q123 (Classical.byContradiction q133)) q224 :); have q226 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q15 true q137 q225 :);
     have q227 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 q3 true q51 q226 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q5 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q179 q180 (Iff.mp q100 q227) :) :);
     have q230 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q18 q13 false q110 q229 :); have q232 := (fun (q197 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q11) =>
     have q219 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q27 q197 :); have q220 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6)) q219 8 :);
     have q221 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q161 _ q220 :); have q222 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q218 _ q221 :);
     have q223 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q211 _ q222 :); (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q21 true q19 true
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 15)) q55 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 137 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 0)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 8)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 9)) 11)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 14))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 137 16))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 137 1)))) 9) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 137 1))))) 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 137 18)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 9)) 20)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 137 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 19))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 17))) 9))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7)) 8) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6)) 8)))) q223 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q21 _ 137 rfl rfl) q230 :) :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q21 true q11 false (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 137 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 0))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 0))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 137 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 6))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 1)))) 2)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 3)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 137 7))) 2)))) q196 1 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q21 _ 137 rfl rfl) q232 :)
   exact Classical.byContradiction q234)

lemma add_ne {x i} (hi : X.Peak w x i) (ht : w.sup t < discRadius C) :
    X.coord (x + p.disc w t) i ≠ 0 :=
  (hi.aff_bound_of_chord (h.add_small x ht)).1

lemma add_bound {x i} (hi : X.Peak w x i) (ht : w.sup t < discRadius C) (j) :
    w.v (X.aff (x + p.disc w t) i j) ≤ w.loss 2 :=
  (w.le_sup _ j).trans (hi.aff_bound_of_chord (h.add_small x ht)).2

lemma add_peak [OAI.NumberTheory.RankCircuits.Mist.Ultra w.v] {x i} (hi : X.Peak w x i)
    (ht : w.sup t < discRadius C) :
    X.Peak w (x + p.disc w t) i :=
  hi.of_chord_lt_one (by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 qi3 qi4
                          let q2 := x + disc p w t
                          let q3 := PV.chord X.toPV w x q2
                          let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
                          let q5 := Real.log q3
                          have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q7 := World.loss w 2
                          let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q7
                          let q9 := Real.log q8
                          let q10 := Real.log q7
                          let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 q5
                          let q12 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 23) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3)
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) =>
                            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) q5) fun (h : Nat) => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                            (nat_lit 2) (fun (h : Nat) => Real.log q4) fun (h : Nat) => q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5)
                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => q10) fun (h : Nat) =>
                            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => q11) fun
                            (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q10)))
                          have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 0 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                            (Real.log q4) q5) 23 rfl rfl
                          have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 1 q5 23 rfl rfl
                          have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 2 (Real.log q4) 23 rfl rfl
                          have q16 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) q5
                          have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16
                          have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q17 2
                          have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 3 q9 23 rfl rfl
                          have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 4 q10 23 rfl rfl
                          have q21 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 5 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 23 rfl rfl
                          have q22 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q7
                          have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q12 q9 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3)) q19 q10
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4)) q20 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 23 5)) q21 q22
                          have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q12 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5)))) q23
                          have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ q24
                          have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 6 q11 23 rfl rfl
                          have q27 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q9 q5
                          have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q12 q11 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6)) q26 q5
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1)) q14 q9 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3)) q19 q27
                          have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q12 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3)))) q28
                          have q30 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 q10
                          have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q12 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q10) 23 rfl rfl
                          have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q20 _ _ q14 q30
                          have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q32
                          have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q33
                          have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q11 _ q34
                          have q36 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                          have q37 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q36
                          have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 q37
                          have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q12 true q11 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2)))) 2)
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5))))))
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 23 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1)))))) q35
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5))) q38
                          have q40 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) false Real.log_one
                          have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q15 q40
                          have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times OAI.NumberTheory.RankCircuits.Mist.kit q12 true q11 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2)) q41 2
                          have q43 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q3
                          have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q3 q4
                          let q50 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 q3
                          have q51 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q3 q8
                          have q52 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q8 q3
                          have q55 := fun (q49 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q50) => have q53 := (@Iff.mpr _
                            (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q50) q52 q49 :); (Iff.mp q51 (@add_small _ _ _ _ _ h _ qi1 qi2 qi3 x ht) q53 :)
                          have q56 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q7 q8 rfl true true
                          have q57 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ q4 true (@World.loss_ultra _ qi4 2)
                          have q60 := fun (q48 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) => have q58 := (@Iff.mpr
                            (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) q57 q48 :);
                            (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q8 q3 false q55 (PV.chord_nonneg X.toPV w x q2) (Iff.mpr q56 q58) :)
                          have q67 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q7
                          have q68 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q7)) q67
                            (PV.chord_le X.toPV w x q2)
                          have q76 := fun (q1 : ¬q3 < 1) => have q46 := (fun (q44 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q4 q3) => q1 (@Iff.mpr (q3 < 1) _ q45 q44) :); have q47 := (@Iff.mp _
                            (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q3)) q43
                            (Classical.byContradiction q46) :); have q61 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 q3 false q47 q60 :);
                            have q62 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q13 q61 :); have q63 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0))) q62 2 :); have q66 := (fun (q64 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) =>
                            OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q8 q3 false q55 (PV.chord_nonneg X.toPV w x q2) (@Iff.mpr _ _ q56 (@Iff.mpr _ _ q57 (@OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q4 q3 _ q47 q64))) :);
                            have q69 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q7 false q68 q66 :); have q70 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q11 true _ _ q31 q69 :);
                            have q71 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q63 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 7))) q70 :);
                            have q72 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q12 true q11 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                            (Nat.pow 23 2)) 2) q42 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 7)))) q71 :);
                            have q73 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q39 _ q72 :); have q74 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q8 q3 false q55 q66 :);
                            (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q12 true q11 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6))
                               (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 23 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1)))
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2)))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                               (Nat.pow 23 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6))
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3)))))
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                               (Nat.pow 23 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2)) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 7)))))) q73 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q12 _ 23 rfl rfl) q74 :)
                          exact Classical.byContradiction q76))

end Ready

end SAV.AV.Params
