-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Disc.Estimates
public import OAI.NumberTheory.ShaAV.Disc.Eval
public import OAI.NumberTheory.ShaAV.Analytic.Lipschitz

/-!
# Translation

We use the standard addition polynomials to prove analyticity in a translated
disc. For a peak coordinate on the translating point, we use the same
coordinate on its sum and difference with the varying point. The corresponding
entry of the addition polynomial matrix starts at 1, allowing us to invert.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

variable {X : AV}

private noncomputable def entry (p : X.Params) (w : World)
    (x : X) (i j : X.ι) (t : Fin X.g → ℂ) : ℂ :=
  (X.addPoly j i).eval (fun k =>
    X.aff x i (ofLex k).1 * X.aff (p.disc w t) X.den (ofLex k).2)

variable [X.Standard] {p : X.Params} {w : World}
  {x : X} {i : X.ι} {t : Fin X.g → ℂ}

private lemma entry_eq (j) :
    let y := p.disc w t
    entry p w x i j t =
      ((X.coord x i * X.coord y X.den)⁻¹)^2 *
        (X.para x y * X.coord (x+y) j * X.coord (x-y) i) := by
  intro y
  rw [← X.addPoly_eval, ← (X.addPoly_homogeneous j i).eval_smul, entry]
  congr 2
  funext k
  change _ = (X.coord x i * X.coord y X.den)⁻¹ * (X.coord x (ofLex k).1 * X.coord y (ofLex k).2)
  rw [PV.aff, PV.aff, div_mul_div_comm, div_eq_inv_mul]

private lemma aff_mul_entry (he : X.coord (x + p.disc w t) i ≠ 0) (j) :
    X.aff (x + p.disc w t) i j * entry p w x i i t = entry p w x i j t := by
  rw [PV.aff, div_mul_eq_mul_div, div_eq_iff he, entry_eq, entry_eq]
  ring

namespace Ready

variable {s : p.System 0} {C : ℝ} (h : Ready s w C)
include h

private lemma entry_zero (hi : X.Peak w x i) :
    entry p w x i i 0 = 1 := by
  rw [entry_eq, h.zero, para_zero_right, add_zero, sub_zero, coord_zero_den]
  field_simp [hi.ne]

private lemma entry_bound [MetricKit] [X.Algebraic] (hi : X.Peak w x i)
    (ht : w.sup t < solveRadius C) (j) :
    w.v (entry p w x i j t) ≤ C ^ 6 := by
  refine (w.v_eval_le_of_isHomogeneous (X.addPoly_homogeneous j i)
    (sq_nonneg C) (X.addPoly_coeff_le w j i) ?_).trans ?_
  · intro k
    rw [map_mul]
    have h1 := hi.aff_le (ofLex k).1
    have h2 := (w.le_sup _ (ofLex k).2).trans (h.bound ht)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (PV.aff X.toPV x i (DFunLike.coe ofLex k).1)
     let q3 := DFunLike.coe (World.v w) (PV.aff X.toPV (disc p w t) (den X) (DFunLike.coe ofLex k).2)
     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
     let q5 := Real.log q4
     let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2
     let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)
     have q8 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 0
       (Real.log q2) 21 rfl rfl
     have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 1
       (Real.log q3) 21 rfl rfl
     have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 2
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) 21 rfl rfl
     have q11 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))
     have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11
     have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 3
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) 21 rfl rfl
     have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 4 q5 21 rfl rfl
     have q15 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5
     have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q10 q15
     have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q16
     have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ q17
     have q19 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)
     have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 q7 21 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 21 rfl rfl) _ _ q14 q19
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q20
     have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 7
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) 21 rfl rfl
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 8 (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) 21 rfl rfl
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q8 q24
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 9
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)) 21 rfl rfl
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) 6
       (Real.log q6) 21 rfl rfl
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q9 q28
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q29
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q30
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ q31
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q32
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6
     let q40 := DFunLike.coe (World.v w) (X.coord (disc p w t) (DFunLike.coe ofLex k).2)
     let q41 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q40 (DFunLike.coe (World.v w) (X.coord (disc p w t) (den X)))
     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q40 (DFunLike.coe (World.v w) (X.coord (disc p w t) (den X)))
     have q43 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord (disc p w t) (DFunLike.coe ofLex k).2)
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit (DFunLike.coe (World.v w) (X.coord (disc p w t) (den X)))
       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (DFunLike.coe (World.v w) (X.coord (disc p w t) (den X)))) rfl true false
     have q45 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord (disc p w t) (den X))
     have q46 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q40 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (DFunLike.coe (World.v w) (X.coord
       (disc p w t) (den X)))) q41 q42 false false (And.left q43) (Iff.mpr q44 (And.left q45))
     have q47 := PV.v_aff X.toPV w (disc p w t) (den X) ((DFunLike.coe ofLex k).2)
     have q48 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false q47
     have q49 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q41) q48 q46
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q6
     have q51 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q6)) q50 h2
     have q53 := fun (q39 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q6) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q3 q6 true q51 q39 q49
     let q59 := DFunLike.coe (World.v w) (X.coord x (DFunLike.coe ofLex k).1)
     let q60 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q59 (DFunLike.coe (World.v w) (X.coord x i))
     have q61 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q59 (DFunLike.coe (World.v w) (X.coord x i))
     have q62 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x (DFunLike.coe ofLex k).1)
     have q63 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit (DFunLike.coe (World.v w) (X.coord x i)) (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
       (DFunLike.coe (World.v w) (X.coord x i))) rfl true false
     have q64 := @OAI.NumberTheory.RankCircuits.Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
     have q65 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q59 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (DFunLike.coe (World.v w)
       (X.coord x i))) q60 q61 false false (And.left q62) (Iff.mpr q63 (And.left q64))
     have q66 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (PV.v_aff X.toPV w x i ((DFunLike.coe ofLex k).1))
     have q67 := @Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q60) q66 q65
     have q81 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)
     have q82 := @Iff.mp (q2 ≤ 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) q81 h1
     have q92 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) true Real.log_one
     have q93 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q23 q92
     have q103 := fun (q1 : (¬q2 * q3 ≤ C ^ 2 :)) => have q38 := (fun (q35 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6)) => have q37 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q6)) q36 q35 :); (q1 q37 :) :); have q57 := (fun
       (q34 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q2) => have q54 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q2 true q34 :);
       have q55 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q54 q49 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q4 q6 false q38 (Classical.byContradiction q53) q55 :) :); have q71 := (fun
       (q58 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) => have q68 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 true q58 :);
       have q69 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q67 q68 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q4 q6 false q38 (Classical.byContradiction q53) q69 :) :);
       have q72 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2 q3 q4 rfl q57 q71 :); have q73 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q72 :);
       have q74 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) false q73 :); have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q13 q74 :);
       have q76 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q33 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 3)) q75 :); have q80 := (fun
       (q77 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q77 q49 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q4 q6 false q38 (Classical.byContradiction q53) q78 :) :); have q83 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) false q82 q80 :); have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q22 q83 :); have q88 := (fun
       (q85 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q86 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q67 q85 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q4 q6 false q38 (Classical.byContradiction q53) q86 :) :); have q89 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 q6 false q51 q88 :);
       have q90 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q26 q89 :); have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 7))) q84 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 9))) q90 :);
       have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 8))) q93 _ q91 :);
       have q95 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q76 _ q94 :); have q100 := (fun (q96 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) =>
       have q97 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q3 q6 true q51 q96 :); have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q2 q3 q4
       (@Eq.refl ℝ q4) false true q67 q97 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q4 q6 false q38 (Classical.byContradiction q53) q98 :) :);
       have q101 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q4 q6 false q38 q100 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 21, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
               OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h =>
               OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h => q7) fun h => Real.log q6)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (fun h => Real.log
          (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit)) fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log q6)))) }) true q7 true
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 5)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 21 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 5))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 4))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 8)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 0)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 21 1))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 21 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 21 9)))))) q95 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 21 rfl rfl) q101 :)
     exact Classical.byContradiction q103)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.loss w (Nat.cast (Finset.card (MvPolynomial.support (addPoly X j i))))
     let q3 := (slack X).toFun w
     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
     let q5 := Real.log q4
     let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 2
     let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q4 q6
     let q8 := Real.log q7
     let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6
     let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log q9)
     have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 0 (Real.log q2) 43 rfl rfl
     have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 1 (Real.log q3) 43 rfl rfl
     have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 2 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log q3)) 43 rfl rfl
     have q14 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))
     have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14
     have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) 43 rfl rfl
     have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 4 q5 43 rfl rfl
     have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5
     have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q13 q18
     have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q19
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q15 _ q20
     have q22 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 2
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 5 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) 43 rfl rfl
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 6 (Real.log C) 43 rfl rfl
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q23 _ _ q24 _ _ q22
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q25
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q26 2
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 43 rfl rfl) _ _ q23 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow _ 2))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ q5 _ q17 _ _
       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 8 _ 43 rfl rfl) rfl)
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q28
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q29
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) 43 rfl rfl
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 10 q8 43 rfl rfl
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 8 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) 43 rfl rfl
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q34
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q35
     have q37 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 6
     have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 43 rfl rfl) _ _ q24 _ _ q37
     have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q38
     have q40 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q8 (Real.log q9)
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 q10 43 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 11 _ 43 rfl rfl) _ _ q32 q40
     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q41
     have q43 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 13 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
       (Real.log C)) 43 rfl rfl
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)
     have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q43 _ _ q24 _ _ q11 q44
     have q46 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 14 _ 43 rfl rfl) _ _ q24 _ _ q12 q46
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q45 _ q47
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q42 _ q48
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q49
     have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q50
     have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q10 _ q51
     have q55 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9
     have q58 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C q9 3 rfl
     have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q3
     have q78 := @Iff.mp (1 ≤ q3) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q3)) q77 (Slack.one_le (slack X) w)
     have q81 := fun (q75 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) => have q76 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q75 :);
       have q79 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q3 true q78 q76 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q79 :)
     have q83 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) q6 1 rfl
     have q87 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 C
     have q88 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 C)) q87 (Budget.add_card
       (toBudget h) j i)
     have q94 := fun (q91 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q92 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
       (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q3 true q78 q91 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q92 :)
     have q95 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 C
     have q96 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 C)) q95 (Budget.slack
       (toBudget h))
     have q97 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q3 C false q96 q94
     have q98 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
       ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
            OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
            (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
            Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) 14 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3)
       (Real.log C)) 43 rfl rfl
     have q99 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q98 q97
     have q104 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link _ _ _ _ (@Eq.refl ℝ q6)
     have q105 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2) 1 rfl
     have q106 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C q9 5 rfl
     have q117 := fun (q1 : (¬q2 * q3 * (C ^ 2) ^ 2 ≤ C ^ 6 :)) => have q57 := (fun (q54 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9)) => have q56 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 q9)) q55 q54 :); (q1 q56 :) :); have q62 := (fun
       (q53 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) => have q59 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q4 q6 q7
       (@Eq.refl ℝ q7) q53 :); have q60 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q59 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q57 q58 q60 :) :);
       have q63 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q62 :); have q64 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) false q63 :);
       have q65 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q16 q64 :); have q66 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q52 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3)) q65 :);
       have q70 := (fun (q67 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) =>
       have q68 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q67 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q57 q58 q68 :) :);
       have q71 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q70 :); have q72 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) false q71 :);
       have q73 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q72 :); have q86 := (fun (q74 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
       have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q74 (Classical.byContradiction q81) :); have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true false q82 q83 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q57 q58 q84 :) :); have q89 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 C false q88 q86 :);
       have q90 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q10 true _ _ q43 q89 :); have q100 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 13))) q90 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 14))) q99 :);
       have q101 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 9)) q73 _ q100 :); have q102 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q66 _ q101 :);
       have q114 := (fun (q103 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) => have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q58 q103 :); have q108 := (@Iff.mp
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q106 q107 :); have q109 := (@Iff.mpr
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2))
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q105 q108 :); have q110 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6)
       (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) q104 q109 :);
       have q111 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q4 q6 q7 (@Eq.refl ℝ q7) q110 :);
       have q112 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true q111 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q7 q9 false q57 q58 q112 :) :);
       have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q7 q9 false q57 q114 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
          ({ base := 43, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (fun h => Real.log q3) fun h =>
               OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
               (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (fun h =>
               Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 2)) fun h => Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 10
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 8 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 7 (fun h => Real.log q6) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 9 (fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q5 (Real.log q6)) q8) fun h => q8))
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 12 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 11 (fun h => Real.log q9) fun h => q10)
          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 13 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log C)) fun h =>
          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log C)))) }) true q10 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12))
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 12 _ 43 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 5)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 6)) 2)))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 7)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 5)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 9))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 8))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 11)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6)) 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 0)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 14)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 43 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 1)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 3)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 43 14)))))) q102 0
          (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 43 rfl rfl) q115 :)
     exact Classical.byContradiction q117)

omit [X.Standard] in
private lemma analytic_entry (x : X) (i j) :
    w.Analytic (fun _ => solveRadius C) (entry p w x i j) :=
  w.analytic_eval _ (fun k => (w.analytic_const _ _).mul (h.analytic (ofLex k).2))

variable [MetricKit] [X.Algebraic]

set_option maxRecDepth 20000 in
private lemma entry_close (hi : X.Peak w x i) (t) (ht : t ∈ w.disc (fun _ => discRadius C)) :
    w.v (entry p w x i i t - 1) < w.v 1 := by
  rw [map_one, ← h.entry_zero hi]
  have ht' := w.sup_lt h.disc_pos ht
  have hl : 0 ≤ w.sup t / solveRadius C := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := solveRadius C
                                               have q4 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit (World.sup w t) q2
                                               have q5 := @Finite.of_fintype (Fin (g X)) (Fin.fintype (g X))
                                               have q6 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q2
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q2) rfl true false
                                               have q7 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ false (solveRadius_eq C)
                                               have q8 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                               have q9 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q8 true false
                                               have q10 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl false
                                               have q14 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                                               have q15 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q14 (Budget.one
                                                 (toBudget h))
                                               have q19 := fun (q1 : ¬0 ≤ World.sup w t / q2) => have q13 := (fun (q3 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false C) => have q11 := (@Iff.mpr
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q7 (Iff.mpr q9
                                                 (Iff.mpr q10 q3)) :); have q12 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit (World.sup w t)
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q2) (OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit
                                                 (World.sup w t) q2) q4 false false (@World.sup_nonneg w _ q5 t) (Iff.mpr q6 q11) :); (q1 q12 :) :); have q16 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q15 q13 :);
                                                 have q17 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover OAI.NumberTheory.RankCircuits.Mist.kit
                                                 (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) q16 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q17 :)
                                               exact Classical.byContradiction q19)
  have hlip := (h.analytic_entry x i i).lipschitz
    (fun u hu => h.entry_bound hi (w.sup_lt h.solve_pos hu) i)
    (x := t) (fun k => h.relax (ht k))
    (w.zero_mem_disc (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := solveRadius C
                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q4 := World.loss w 2
                                   have q5 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q4 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)
                                   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
                                   have q8 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q7
                                   have q12 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                                   let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4
                                   have q14 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q13 rfl false false
                                   have q16 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
                                   have q18 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl true
                                   have q19 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                   have q20 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q19 true true
                                   have q21 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                                   have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q7 C
                                   have q25 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q7 C)) q24 (Budget.one (toBudget h))
                                   have q28 := fun (q17 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q2) =>
                                     have q22 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q2 true q17 :); have q23 := (@Iff.mp
                                     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q21 q22 :);
                                     have q26 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q7 C true q25 (Iff.mp q18 (Iff.mp q20 q23)) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q26 :)
                                   have q34 := fun (q29 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) => have q30 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q29 :);
                                     have q31 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2)
                                     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q21 q30 :); have q32 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q7 C true q25 (Iff.mp q18
                                     (Iff.mp q20 q31)) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q32 :)
                                   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q13 rfl true false
                                   have q39 := fun (q36 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q7) => have q37 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q36 :);
                                     (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q37 :)
                                   let q41 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
                                   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q41
                                   have q55 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 0
                                   have q60 := fun (q57 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)) =>
                                     have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q57 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat _ q58 :)
                                   have q68 := fun (q1 : ¬0 < q2 / q4) => have q46 := (fun (q43 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q41) => have q45 := (@Iff.mpr (0 < q2 / q4)
                                     (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q41) q44 q43 :); (q1 q45 :) :); have q52 := (fun (q6 : ¬(q4 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra
                                     (World.v w))) => have q9 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q6) :); have q10 := (@Iff.mp (q4 = 1)
                                     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q7)) q8 q9 :);
                                     have q11 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q10 :); have q40 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q4 q7 false q11 (Classical.byContradiction q39) :);
                                     have q42 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q41 q16 _ _ (Classical.byContradiction q34) (Iff.mpr q35 q40) :);
                                     have q47 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q42 (Classical.byContradiction q46) :); have q49 := (fun
                                     (q15 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) =>
                                     OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2 q13 q41 q16 q28 q15 q47 :);
                                     have q50 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true (Iff.mp q14 (Classical.byContradiction q49)) :);
                                     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4 q7 false q11 q12 q50 :) :); have q53 := (@Iff.mp (q4 = 2)
                                     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4
                                     (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) q5 (And.left (Classical.byContradiction q52)) :); have q54 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q53 :);
                                     have q61 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q4 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q54 (Classical.byContradiction q60) :);
                                     have q62 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q41 q16 _ _ (Classical.byContradiction q34) (Iff.mpr q35 q61) :);
                                     have q63 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q62 (Classical.byContradiction q46) :); have q65 := (fun
                                     (q56 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) =>
                                     OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2 q13 q41 q16 q28 q56 q63 :);
                                     have q66 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true (Iff.mp q14 (Classical.byContradiction q65)) :);
                                     (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q4 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2) false q54 q55 q66 :)
                                   exact Classical.byContradiction q68))) hl (fun k => by
      rw [div_mul_cancel₀ _ h.solve_pos.ne', Pi.zero_apply, sub_zero]
      exact w.le_sup t k)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (entry p w x i i t - entry p w x i i 0)
   let q3 := World.sup w t
   have q4 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (discRadius C)) (Real.log q3)
   let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
   let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log (discRadius C)) (Real.log q3)
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q8 := World.loss w 4
   let q9 := Real.log q8
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q8 (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6)
   let q11 := Real.log q10
   let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q3 (solveRadius C)
   let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q15 := World.loss w 8
   let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
     (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q5)
   let q17 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4))
   let q18 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9610580967) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) fun (h : Nat) => Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2)
     (fun (h : Nat) => Real.log q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) => q6) fun (h : Nat) => Real.log q3)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) => Real.log (discRadius C)) fun
     (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 6))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) =>
     Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => q9) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9
     (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 6))))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 6)))) q11) fun (h : Nat) => q11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun
     (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (fun
     (h : Nat) => Real.log (solveRadius C)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 16) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C)))) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C)))) (Real.log q12))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (fun (h : Nat) => Real.log q12) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18) (fun
     (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q12)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q12)) (Real.log q13)))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 29)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 24) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 21)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20) (fun (h : Nat) => Real.log q13) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (Real.log q2) (Real.log q13)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 22) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (Real.log q15) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 23) (fun (h : Nat) => Real.log q15) fun (h : Nat) => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 20))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 26)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 25) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 20)))) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log
     (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 27) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat
     (nat_lit 2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 28) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69314) q5) fun (h : Nat) => q5))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 34) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 31)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 30) (fun (h : Nat) => q16) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q5)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 32) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q5))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 33) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 4))) fun (h : Nat) => q17)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 37) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 35) (fun (h : Nat) => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 36) (fun (h : Nat) => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5)))) fun (h : Nat) => Real.log
     (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 38) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 39) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q5)) fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q5)))))))
   have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 3 q6 9610580967 rfl rfl
   have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 4 (Real.log q3) 9610580967 rfl rfl
   have q21 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 5 (Real.log (discRadius C)) 9610580967 rfl rfl
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q4
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q22
   have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q23 4000
   have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 6 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 7 _ 9610580967 rfl rfl) 1 6 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 6))) 4000
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q25
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 2 (Real.log q5) 9610580967 rfl rfl
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 0 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)) 9610580967 rfl rfl
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 1 (Real.log q2) 9610580967 rfl rfl
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q2)
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q27 q30
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q31 4000
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q32 _ q26
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 11 q11 9610580967 rfl rfl
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 10 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))) q11) 9610580967 rfl rfl
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))) 9610580967 rfl rfl
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))) q11
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q35 _ _ q34 _ _ q36 q37
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q38
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q39 4000
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 12 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 13 _ 9610580967 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 14 _ 9610580967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) 4000
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q41
   have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 q9 _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 8 q9 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 6 _ 9610580967 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 9 _ 9610580967 rfl rfl) rfl) 4000) _ q42
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q43
   have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 16 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 17 _ 9610580967 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 15 _ 9610580967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) 4000
   have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q45 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 q11 _ q34 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 17 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 18 _ 9610580967 rfl rfl) rfl) 4000)
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _ q20 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 12 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 15 _ 9610580967 rfl rfl) rfl) 4000) _ q46
   have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 19 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 20 _ 9610580967 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 18 _ 9610580967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) 4000
   have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 21 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2)
     (Real.log q13)) 9610580967 rfl rfl
   have q50 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 20 (Real.log q13) 9610580967 rfl rfl
   have q51 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q13)
   have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q49 _ _ q50 _ _ q29 q51
   have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q52 4000
   have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q48 _ q53
   have q55 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 7 (Real.log C) 9610580967 rfl rfl
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 23 (Real.log q15) 9610580967 rfl rfl
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log C)
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 22 _ 9610580967 rfl rfl) _ _ q55 _ _ q56 q57
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q58 36000
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 24 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) 9610580967 rfl rfl
   have q61 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20
   have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q60 _ _ q55 _ _ q61
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q62 4000
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q63
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q54 _ q64
   have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q65
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q66
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 25 _ 9610580967 rfl rfl) _ _ q60 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 14 _ 9610580967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) 4000
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 25 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) 9610580967 rfl rfl
   have q70 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (discRadius_eq C)
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q21 _ _ q69 q70
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q71
   have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q72 4000
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q73 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 26 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 27 _ 9610580967 rfl rfl) 1 100000
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row _ 100000)))
   have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q68 _ q74
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 30 q16 9610580967 rfl rfl
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 28 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q5) 9610580967 rfl rfl
   have q78 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 26 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
     (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) 9610580967 rfl rfl
   have q79 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
     (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q5)
   have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q76 _ _ q77 _ _ q78 q79
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q80
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q81 69315
   have q83 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 28 _ 9610580967 rfl rfl) q5 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 29 q5 9610580967 rfl rfl) 1 69314
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q5 69314)) 69315) _ q82
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 31 _ 9610580967 rfl rfl) q5 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 29 q5 9610580967 rfl rfl) 1 69315
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q5 69315))) 69314
   have q85 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 31 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q5) 9610580967 rfl rfl
   have q86 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)))
     (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q5)
   have q87 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 32 _ 9610580967 rfl rfl) _ _ q85 _ _ q78 q86
   have q88 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q87 69314
   have q89 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q84 _ q88
   have q90 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q83 _ q89
   have q91 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ q90
   have q92 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 33 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 27 _ 9610580967 rfl rfl) 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 2))) 4000
   have q93 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 35 _ 9610580967 rfl rfl) _ _ q55 1 5 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5))) 4000
   have q94 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 34 q17 9610580967 rfl rfl
   have q95 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 33 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4)) 9610580967 rfl rfl
   have q96 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 8 q9 9610580967 rfl rfl
   have q97 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4))
   have q98 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q94 _ _ q95 _ _ q96 q97
   have q99 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q98 4000
   have q100 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q99 _ q93
   have q101 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q92 _ q100
   have q102 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 13 (Real.log (solveRadius C)) 9610580967 rfl rfl
   have q103 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 36 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) 9610580967 rfl rfl
   have q104 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (solveRadius_eq C)
   have q105 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q102 _ _ q103 q104
   have q106 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q105 4000
   have q107 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 36 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 35 _ 9610580967 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 14 _ 9610580967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)) 4000) _ q106
   have q108 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 37 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)) 9610580967 rfl rfl
   have q109 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))
   have q110 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 38 _ 9610580967 rfl rfl) _ _ q108 _ _ q56 q109
   have q111 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q110
   have q112 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q111 36000
   have q113 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 37 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 27 _ 9610580967 rfl rfl) 1 3
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 3)) 36000) _ q112
   have q114 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q107 _ q113
   have q115 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q101 _ q114
   have q116 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q91 _ q115
   have q117 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q67 _ q116
   have q118 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ q117
   have q119 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 14 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 9610580967 rfl rfl
   have q120 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
   have q121 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q120
   have q122 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q119 q121
   have q123 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))) q122 4000
   have q124 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) false Real.log_one
   have q125 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q27 q124
   have q126 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)) q125 4000
   have q127 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q123 _ q126
   have q128 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q118 _ q127
   have q129 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q2
   have q131 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q5
   have q134 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
   have q141 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q13
   have q142 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q13)) q141 hlip
   have q151 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q3 (solveRadius C)
   have q183 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q15 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)
   have q185 := Iff.refl (¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))
   have q187 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _ q78 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 27 _ 9610580967 rfl rfl) 1 100000 (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row _ 100000))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _ q77 q5 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 29 q5 9610580967 rfl rfl) 1 69314 (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q5 69314)) 69315)
   have q188 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q187 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q18 _ q82 _ q84)
   have q189 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q88 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _ q95 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 27 _ 9610580967 rfl rfl) 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 2)) 50000)
   have q190 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ q98) 50000
   have q191 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q5)
   have q192 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 39 _ 9610580967 rfl rfl) _ _ q27 _ _ q96 q191
   have q193 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q192 50000
   have q194 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q190 _ q193
   have q195 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q189 _ q194
   have q196 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q188 _ q195
   have q197 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q16 _ q196
   have q198 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) true Real.log_one
   have q199 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q16 _ _ _ q27 q198
   have q200 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2))) q199 50000
   have q201 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q197 _ q200
   have q202 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q16 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 32 _ 9610580967 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_upper)
   have q203 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 32))) q202 69314
   have q204 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q8 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4)
   have q207 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 6 _ 9610580967 rfl rfl) _ _ q55 1 6 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 6))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q18 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 q9 _ q96 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 6 _ 9610580967 rfl rfl) _ _ q36 rfl) _ q39)
   have q208 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q18 _ q31 _ q23) _ q207
   have q209 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 12 _ 9610580967 rfl rfl) _ _ q102 _ _ q119 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _ q20 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 12 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 15 _ 9610580967 rfl rfl) rfl)
   have q210 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 q11 _ q34 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 17 _ 9610580967 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 18 _ 9610580967 rfl rfl) rfl) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 19 _ 9610580967 rfl rfl) _ _ q50 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 18 _ 9610580967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)))
   have q211 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 16 _ 9610580967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 17 _ 9610580967 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 15 _ 9610580967 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ q210
   have q212 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q209 _ q211
   have q213 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q208 _ q212
   have q214 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q18 _ _ q69 _ _ q60 _ _ q119
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _ q72
   have q215 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q62 _ q214
   have q216 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q18 _ q52 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q18 _ q58 9)) _ q215
   have q217 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q192 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q18 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 35 _ 9610580967 rfl rfl) _ _ q55 1 5 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5)))
   have q218 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 35 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) 9610580967 rfl rfl
   have q219 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)
   have q220 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q103 _ _ q218 _ _ q119 q219
   have q221 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q5)
   have q222 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 40 _ 9610580967 rfl rfl) _ _ q27 _ _ q56 q221
   have q223 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q222
   have q224 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q223 9
   have q225 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q105 _ q224
   have q226 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q220 _ q225
   have q227 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q217 _ q226
   have q228 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q216 _ q227
   have q229 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q213 _ q228
   have q230 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ q229
   have q231 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q230 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))) q122
   have q232 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)) q125 9
   have q236 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q15 q5
   have q241 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q15 C
   have q242 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q15 C)) q241 (Budget.eight
     (toBudget h))
   have q246 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q8 q5
   have q252 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 40 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15)
     (Real.log q5)) 9610580967 rfl rfl
   have q264 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q3 (discRadius C)
   have q265 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (discRadius C) q3
   have q267 := fun (q263 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (discRadius C) q3)) =>
     have q266 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (discRadius C) q3)) q265 q263 :);
     (Iff.mp q264 ht' q266 :)
   have q269 := @Finite.of_fintype (Fin (g X)) (Fin.fintype (g X))
   have q300 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 6
   have q310 := fun (q307 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q16) => have q308 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q307 :);
     (OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_lower q308 :)
   have q311 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q76 (Classical.byContradiction q310)
   have q312 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 30)) q311 69315
   have q313 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 32 _ 9610580967 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_upper)
   have q314 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 32))) q313 69314
   have q315 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q312 _ q314
   have q320 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q18 38 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log
     (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) 9610580967 rfl rfl
   have q330 := fun (q1 : ¬q2 < 1) => have q132 := (fun (q130 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q5 q2) => q1 (@Iff.mpr (q2 < 1) _ q131 q130) :); have q133 := (@Iff.mp _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q2)) q129 (Classical.byContradiction q132) :);
     have q135 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q5 q2 false q133 q134 :); have q136 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q28 q135 :);
     have q137 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 0))) q136 4000 :); have q146 := (fun
     (q138 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10) => have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q10 q12 q13
     (@Eq.refl ℝ q13) q138 :); have q140 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q139 :);
     have q143 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q13 true q142 q140 :); have q144 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q133 q143 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q144 :) :); have q147 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q146 :);
     have q148 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 6))) q11) false q147 :);
     have q149 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q35 q148 :); have q150 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 10)) q149 4000 :); have q158 := (fun (q152 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12) =>
     have q153 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q10 q12 q13 (@Eq.refl ℝ q13) q152 :);
     have q154 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q153 :); have q155 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q13 true q142 q154 :);
     have q156 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q133 q155 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q156 :) :); have q159 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q151 q158 :);
     have q160 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q3) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C))))
     (Real.log q12)) false q159 :); have q161 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 16 _ 9610580967 rfl rfl) q160 :);
     have q162 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 16)) q161 4000 :);
     have q163 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q150 _ q162 :); have q164 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q137 _ q163 :);
     have q165 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q128 _ q164 :); have q171 := (fun (q166 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) =>
     have q167 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q166 :); have q168 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q13 true q142 q167 :);
     have q169 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q133 q168 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q169 :) :); have q172 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q171 :);
     have q173 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q12)) (Real.log q13)) false q172 :); have q174 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 19 _ 9610580967 rfl rfl) q173 :); have q175 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 19)) q174 4000 :); have q179 := (fun (q176 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
     have q177 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q133 q176 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q177 :) :);
     have q180 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q13 false q142 q179 :); have q181 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q49 q180 :);
     have q182 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 21))) q181 4000 :);
     have q233 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 0))) q136
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 10)) q149 :); have q234 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q232 _ q233 :);
     have q235 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q231 _ q234 :); have q259 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 19)) q174
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 21))) q181 :); have q260 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 16)) q161 _ q259 :); have q277 := (fun (q268 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) =>
     have q270 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero OAI.NumberTheory.RankCircuits.Mist.kit q3 (@World.sup_nonneg w _ q269 t) q268 :);
     have q271 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (solveRadius C)) q12 q151 q270 :);
     have q272 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q10 q12 q13 (@Eq.refl ℝ q13) q271 :);
     have q273 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q272 :); have q274 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q13 true q142 q273 :);
     have q275 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q5 q2 true q133 q274 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q275 :) :); have q278 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s
     (discRadius C) q3 false q267 q277 :); have q294 := (fun (q186 : ¬(q8 = 4 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q247 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _
     (@World.loss_cases w _) q186) :); have q248 := (@Iff.mp (q8 = 1) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 q5)) q246 q247 :); have q249 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q248 :);
     have q250 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q9 (Real.log q5)) true q249 :);
     have q251 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 39 _ 9610580967 rfl rfl) q250 :); have q280 := (fun
     (q206 : ¬(q15 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q237 := (And.left (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q206) :); have q238 := (@Iff.mp (q15 = 1)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q15 q5)) q236 q237 :);
     have q239 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q238 :); have q240 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q15 q5 false q239 q134 :);
     have q243 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q15 C false q242 q240 :); have q244 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 22 _ 9610580967 rfl rfl) q243 :); have q245 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 22))) q244 9 :); have q253 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q238 :);
     have q254 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log q5)) false q253 :);
     have q255 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q252 q254 :); have q256 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 40)) q255 9 :); have q257 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 39))) q251 _ q256 :); have q258 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q245 _ q257 :); have q261 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q260 _ q258 :);
     have q262 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q235 _ q261 :); (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q18 true q6 true
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 3)) q19 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 6)) 1)
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 7)) 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 9)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 9)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 15)))))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 15))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 18)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 18))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 1)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 22)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 23)))) 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 24)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 7)) 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 25)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 24))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 25)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 39)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 8)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 35)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 7)) 5))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 36)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 35))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 36)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 40)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 23))))) 9)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 14)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)) 9)
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 16))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 21))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 22))) 9) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 39)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 40)) 9))))) q262 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q18 _ 9610580967 rfl rfl) q278 :) :);
     have q283 := (fun (q205 : ¬(q8 = 4 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q281 := (And.right (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q205) :); (Iff.mp q185 (And.right
     (Classical.byContradiction q280)) q281 :) :); have q284 := (@Iff.mp (q8 = 4) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 4))) q204 (And.left (Classical.byContradiction q283)) :);
     have q285 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q284 :); have q286 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q17 false q285 :);
     have q287 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q16 _ _ _ q94 q286 :); have q288 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 34)) q287 50000 :); have q289 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 39)))
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ q18 _ q16 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 39 _ 9610580967 rfl rfl) q250) 50000 :);
     have q290 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q288 _ q289 :); have q291 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q203 _ q290 :);
     have q292 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q201 _ q291 :); (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q18 true q16 true
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 30)) q76 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 26)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 27)) 100000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 28)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 29)) 69314))) 69315)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 30)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 28)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 26))))) 69315) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 31)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 29)) 69315)))) 69314))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 31))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 26)))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 33)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 27)) 2))) 50000)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 34)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 33)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 8))))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 39)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 8)))) 50000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2))) 50000)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 32))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 34)) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 39))) 50000)))) q292 69314
     (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q18 _ 9610580967 rfl rfl) OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_lower :) :); have q297 := (fun (q184 : ¬(q15 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) =>
     have q295 := (And.right (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases w _) q184) :); (Iff.mp q185 (And.right (Classical.byContradiction q294)) q295 :) :); have q298 := (@Iff.mp (q15 = 8)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q15
     (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) q183 (And.left (Classical.byContradiction q297)) :); have q299 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q298 :);
     have q301 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q15 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q299 q300 :); have q302 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q15 C false q242 q301 :);
     have q303 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q18 22 _ 9610580967 rfl rfl) q302 :);
     have q304 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 22))) q303 36000 :);
     have q305 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q182 _ q304 :); have q306 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q175 _ q305 :);
     have q316 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ (@Iff.mp _ _ q204 (@And.left _ _ (Classical.byContradiction q294))) :);
     have q317 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q17 true q316 :); have q318 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q94 q317 :);
     have q319 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 34))) q318 4000 :);
     have q321 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q298 :); have q322 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q15) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) false q321 :);
     have q323 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q320 q322 :); have q324 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 9610580967 38)) q323 36000 :); have q325 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q319 _ q324 :); have q326 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q315 _ q325 :);
     have q327 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q306 _ q326 :); have q328 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q165 _ q327 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q18 true q6 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 3))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 9610580967 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 0))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)))) 4000)
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 4)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 5))))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 7)) 6)))) 4000))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 9)))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 9))))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 13)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))))) 4000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 4))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 15)))) 4000)
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 16)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 17)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 15))))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 17)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 18)))) 4000))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 18))))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 1)))) 4000)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 22)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 7)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 23)))) 36000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 24)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 7)) 20))) 4000))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 25)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 24))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 25))))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 26)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 27)) 100000))))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 28)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 29)) 69314))) 69315) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 30)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 28))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 26))))) 69315)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 31)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 29)) 69315)))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 31))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 26)))) 69314)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 33)) 1)
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 27)) 2)))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 34))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 33))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 8)))) 4000)
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 35)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 7)) 5)))) 4000))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 36)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 35)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14)))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 36)))) 4000))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 37)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 27)) 3))) 36000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 38)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 37))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 23))))) 36000)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 14))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 2)) 4000)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 0))) 4000)
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 10)) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 16)) 4000)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 19)) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 21))) 4000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 22))) 36000))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 9610580967 30)) 69315) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 32))) 69314))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 34))) 4000)
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610580967 38)) 36000))))) q328 3999 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q18 _ 9610580967 rfl rfl) q278 :)
   exact Classical.byContradiction q330)

lemma add_analytic (hi : X.Peak w x i) (j) :
    w.Analytic (fun _ => discRadius C) (fun t => X.aff (x + p.disc w t) i j) := by
  have he (k) : w.Analytic (fun _ => discRadius C) (entry p w x i k) :=
    (h.analytic_entry x i k).restrict (fun _ => h.disc_le_solve)
  refine ((he j).mul ((he i).inv_near (h.entry_close hi))).congr fun u hu => ?_
  have hn := OAI.NumberTheory.RankCircuits.EC.World.ne_zero_of_v_sub_lt (h.entry_close hi u hu)
  dsimp only
  rw [← div_eq_mul_inv, div_eq_iff hn]
  exact (aff_mul_entry (h.add_ne hi (w.sup_lt h.disc_pos hu)) j).symm

end Ready

end SAV.AV.Params
