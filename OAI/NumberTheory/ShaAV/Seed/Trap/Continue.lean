-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Metric.Sup
public import OAI.NumberTheory.ShaAV.Seed.Trap.Graph
import OAI.NumberTheory.ShaAV.Seed.Trap.Approx
import OAI.NumberTheory.ShaAV.Metric.Slack

/-!
# Transfer of polynomial relations

Suppose we 'continue' integral (at some nonarchimedean absolute value) tuples so that
any integral polynomial relation on an input tuple holds up to some precision on the
integral output tuple. For a fixed system of polynomial equations over a fixed number field,
a sufficiently precise such continuation ensures that if a tuple solves the system,
the continued tuple is very close to another solution. This is uniform over all places
of the number field extending any finite prime, via `approx_zero`.

Thus, in particular, we can transfer a graph triple (two points and their sum) in
maximal projective frames, getting another graph triple, provided also that the
continued tuples are still primitive.
-/

namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPolynomial

variable {ι σ : Type} {F : Amb}

/-- All integral relations over F hold up to error ε on a new tuple. -/
@[expose] public def Respects (F : Amb) (w : World) (ε : ℝ) (z z' : σ → ℂ) : Prop :=
  ∀ p : MvPolynomial σ ℂ, (∀ d, p.coeff d ∈ F) → (∀ d, w.v (p.coeff d) ≤ 1) →
    p.eval z = 0 → w.v (p.eval z') ≤ ε

private theorem Respects.bound {w : World} {ε B : ℝ} {z z' : σ → ℂ}
    (h : Respects F w ε z z') (hε : 0 < ε) (hB : 0 < B)
    (p : MvPolynomial σ ℂ) (hp : ∀ d, p.coeff d ∈ F)
    (hb : ∀ d ∈ p.support, w.v (p.coeff d) ≤ B) (hz : p.eval z = 0) :
    w.v (p.eval z') ≤ ε * B := by
  by_cases h0 : p = 0
  · rw [h0, map_zero, map_zero]
    exact (mul_pos hε hB).le
  obtain ⟨m, hm, hmax⟩ := p.support.exists_max_image (fun d => w.v (p.coeff d))
    (support_nonempty.mpr h0)
  have pos : 0 < w.v (p.coeff m) := w.v.pos (mem_support_iff.mp hm)
  have he := h (C (p.coeff m)⁻¹ * p) (by
    intro d
    rw [coeff_C_mul]
    exact F.mul_mem (F.inv_mem (hp m)) (hp d)) (by
      intro d
      rw [coeff_C_mul]
      by_cases hd : p.coeff d = 0
      · simp [hd]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := DFunLike.coe (World.v w) ((coeff m p)⁻¹ * coeff d p)
       let q3 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
       let q4 := DFunLike.coe (World.v w) (coeff d p)
       let q5 := DFunLike.coe (World.v w) (coeff m p)
       let q6 := DFunLike.coe (World.v w) (coeff m p)⁻¹
       let q7 : ℝ := Tropic.Op.mul Mist.kit q6 q4
       have q8 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                  Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                  (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h =>
         Tropic.Step.zero Mist.kit))) }) 0 q3 25 rfl rfl
       have q9 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                  Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                  (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) 1
         (Real.log (Tropic.Step.one Mist.kit)) 25 rfl rfl
       have q10 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) 2
         (Real.log q2) 25 rfl rfl
       have q11 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
       have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11)
       have q13 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q5)
       have q14 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) 3
         (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) 25 rfl rfl
       have q15 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) 4
         (Real.log q5) 25 rfl rfl
       have q16 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) 5
         (Real.log q4) 25 rfl rfl
       have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 25 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro _ _ 7 _ 25 rfl rfl) rfl
       have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q13) _ q17
       have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q10 _ _ (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) (@Mist.Rule.eq_log q2 q7 (@Mist.Abs.mul _ _ _ _ _)))
       have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 25 rfl rfl)
         (@Tropic.Op.subRow _ _ _))) _ q19
       have q21 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) 6
         (Real.log q6) 25 rfl rfl
       have q22 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h =>
         Tropic.Step.zero Mist.kit))) }) 10 (Real.log (Tropic.Op.inv Mist.kit q5)) 25 rfl rfl
       have q23 := @Mist.Abs.inv ℂ Complex.instField (World.v w) (coeff m p)
       have q24 := Tropic.Lin.req _ _ _ _ q21 _ _ q22 (Mist.Rule.eq_log _ _ q23)
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro _ _ 11 _ 25 rfl rfl) (@Mist.Rule.log_inv q5))) _
         (Tropic.Lin.rzNeg _ _ _ q24)
       have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q25)
       have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
       have q28 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h =>
         Tropic.Step.zero Mist.kit))) }) 11 (Tropic.Step.zero Mist.kit) 25 rfl rfl
       have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q28 q27)
       have q30 := @mem_support_iff ℂ σ Complex.instCommSemiring p d
       have q31 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q5)) (Tropic.Op.leSub Mist.kit q4 q5) (hmax _ (Iff.mpr q30 hd))
       let q34 : ℝ := Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit)
       have q35 := Tropic.Op.leSub Mist.kit q2 (Tropic.Step.one Mist.kit)
       have q38 := @Mist.Abs.mul ℂ Complex.instField (World.v w) ((coeff m p)⁻¹) (coeff d p)
       have q45 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
       have q46 := Tropic.Step.inv_good Mist.kit q5 (Tropic.Op.inv Mist.kit q5) rfl true true
       have q49 := fun (q44 : Tropic.Good Mist.kit false false q6) => have q47 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit q5)) (Mist.Rule.eq_sign _ _ true q23)
         (Tropic.Step.of_zero Mist.kit q6 true q44) :); (@Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q45 pos (Iff.mp q46 q47) :)
       have q57 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                                   Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Real.log q4)))
                                                   (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h => Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) 8
         (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7)) 25 rfl rfl
       have q59 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
       have q65 := fun (q1 : ¬q2 ≤ 1) => have q37 := (fun (q33 : ¬Tropic.Good Mist.kit true false q34) => have q36 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true q34) q35 (Tropic.Step.sign_cover _ _ q33) :); (q1 q36 :) :);
         have q42 := (fun (q32 : Tropic.Good Mist.kit true true q4) => have q39 := (Tropic.Step.prod_sign _ q6 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q32 :); have q40 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
         (Tropic.Good Mist.kit true true q7) (Mist.Rule.eq_sign _ _ true q38) q39 :); (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q37) (Tropic.Step.pos_one Mist.kit) q40 :) :);
         have q43 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q14 (Mist.Rule.bridge_lr q4 q5 false q31 q42) :); have q54 := (fun (q50 : Tropic.Good Mist.kit false false q4) => have q51 := (Tropic.Step.prod_sign _ q6 _ q7 rfl false _
         (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q4 true q50) :); have q52 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q7) (Mist.Rule.eq_sign _ _ true q38) q51 :);
         (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q37) (Tropic.Step.pos_one Mist.kit) q52 :) :); have q55 := (Tropic.Step.prod_nz Mist.kit q6 q4 q7 rfl q49 q54 :);
         have q56 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7)) false (Mist.Rule.log_mul _ _ _ rfl q55) :); have q58 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q43 (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q57 q56) :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1))
         (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 q59) _ q58 :); have q62 := (fun (q61 : Tropic.Good Mist.kit true true q34) => q1 (@Iff.mpr _ _ q35 q61) :); have q63 := (Mist.Rule.bridge_s q2 (Tropic.Step.one Mist.kit) false q62
         (Tropic.Step.pos_one Mist.kit) :); (Tropic.Lin.finish Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log
                                                                             (Tropic.Step.one Mist.kit)) fun h => Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 4
                                                                             (fun h => Real.log q5) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) (Real.log q7))) (Tropic.fork Mist.kit 9 (fun h =>
                                               Real.log q7) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit))) }) true q3 true (Tropic.Pack.spot (Nat.pow 25 0))
                                               (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                               (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                               (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))
                                               (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q60) 0 (@Tropic.checked _ _ _ 25 rfl rfl) q63 :)
       exact Classical.byContradiction q65)) (by rw [map_mul, hz, mul_zero])
  rw [map_mul, eval_C] at he
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (eval z') p
   let q3 := DFunLike.coe (World.v w) q2
   let q4 : ℝ := Tropic.Op.add Mist.kit (Real.log ε) (Real.log B)
   let q5 : ℝ := Tropic.Op.mul Mist.kit ε B
   let q6 := Real.log q5
   let q7 : ℝ := Tropic.Op.sub Mist.kit q4 q6
   let q8 := Real.log q3
   let q9 : ℝ := Tropic.Op.sub Mist.kit q8 q6
   let q10 := (coeff m p)⁻¹
   let q11 := q10 * q2
   let q12 := DFunLike.coe (World.v w) q11
   let q13 := Real.log q12
   let q14 := DFunLike.coe (World.v w) (coeff m p)
   let q15 := Real.log q14
   let q16 := DFunLike.coe (World.v w) q10
   let q17 : ℝ := Tropic.Op.mul Mist.kit q16 q3
   let q18 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) q8) (Real.log q17)
   let q19 : ℝ := Tropic.Op.inv Mist.kit q14
   let q20 : (Tropic.Basis Mist.kit) := { base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log ε) fun h => Real.log B) (Tropic.fork Mist.kit 2 (fun h => q4)
                                            fun h => q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q6) fun h => q9) (Tropic.fork Mist.kit 6 (fun h => q8) fun h => Tropic.Op.sub Mist.kit q13 (Real.log ε))))
                                            (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q13) fun h => Tropic.Op.sub Mist.kit q15 (Real.log B)) (Tropic.fork Mist.kit 10 (fun h => q15) fun h =>
     Real.log q16)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log q16) q8) fun h => q18) (Tropic.fork Mist.kit 14 (fun h => Real.log q17) (Tropic.fork Mist.kit 15 (fun h => Real.log q19)
     fun h => Tropic.Step.zero Mist.kit)))) }
   have q21 := Tropic.spot_intro Mist.kit q20 0 (Real.log ε) 35 rfl rfl
   have q22 := Tropic.spot_intro Mist.kit q20 1 (Real.log B) 35 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ (Tropic.spot_intro Mist.kit q20 2 q4 35 rfl rfl) (@Eq.refl ℝ q4)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 3 q7 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 4 q6 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 2 q4 35 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q6)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
   have q26 := Tropic.Lin.radd Mist.kit q20 q9 (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro Mist.kit q20 5 q9 35 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro Mist.kit q20 4 q6 35 rfl rfl) q8 (Tropic.Pack.spot
     (Nat.pow 35 6)) (Tropic.spot_intro Mist.kit q20 6 q8 35 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q6)
   have q27 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) q26
   have q28 := Tropic.spot_intro Mist.kit q20 7 (Tropic.Op.sub Mist.kit q13 (Real.log ε)) 35 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ q21 _ _ (Tropic.spot_intro Mist.kit q20 8 q13 35 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log ε))
   have q30 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q20 9 _ 35 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro Mist.kit q20 10 q15 35 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log B))
   have q31 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q20 _ (@Tropic.Lin.radd _ q20 _ _ (@Tropic.spot_intro _ q20 11 _ 35 rfl rfl) q8 _ (Tropic.spot_intro Mist.kit q20 6 q8 35 rfl rfl) _ _
     (@Tropic.spot_intro _ q20 12 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q20 q18 _ (@Tropic.spot_intro _ q20 13 q18 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 12 _ 35 rfl rfl)
     (@Tropic.Op.subRow _ _ _))
   have q33 := Tropic.spot_intro Mist.kit q20 16 (Tropic.Step.zero Mist.kit) 35 rfl rfl
   have q34 := Tropic.spot_intro Mist.kit q20 15 (Real.log q19) 35 rfl rfl
   have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q20 10 q15 35 rfl rfl) _ _ q33 (Mist.Rule.log_inv q14)
   have q36 := @Mist.Abs.inv ℂ Complex.instField (World.v w) (coeff m p)
   have q37 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q20 11 _ 35 rfl rfl) _ _ q34 (Mist.Rule.eq_log _ _ q36)
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q20 q13 _ (Tropic.spot_intro Mist.kit q20 8 q13 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 14 _ 35 rfl rfl) (@Mist.Rule.eq_log q12 q17 (@Mist.Abs.mul _ _ _ q10 q2))) _
     (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q31) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q38)
   have q40 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q42 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) ε
   have q44 := fun (q41 : Tropic.Good Mist.kit false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good Mist.kit true true ε) q42 hε (Tropic.Step.of_zero Mist.kit ε true q41)
   have q46 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q14
   have q47 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 B)) (Tropic.Op.leSub Mist.kit q14 B) (hb _ hm)
   have q50 := fun (q45 : Tropic.Good Mist.kit false false B) => have q48 := (Mist.Rule.bridge_nn q14 B true q47 (Tropic.Step.of_zero Mist.kit B true q45) :); (@Iff.mp (0 < q14) (¬Tropic.Good Mist.kit true true q14) q46 pos q48 :)
   have q51 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit ε B q5 rfl q44 q50)
   have q52 := Tropic.Lin.ofGood Mist.kit q20 true q9 true q7 (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro Mist.kit q20 3 q7 35 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 true q51)
   have q53 := Tropic.Lin.plus Mist.kit q20 true q9 (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q33 q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q52
   have q54 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q39) _ q53
   have q57 := Tropic.Step.inv_good Mist.kit q14 q19 rfl true true
   have q60 := fun (q56 : Tropic.Good Mist.kit false false q16) => have q58 := (@Iff.mp (Tropic.Good Mist.kit true true q16) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q36)
     (Tropic.Step.of_zero Mist.kit q16 true q56) :); (@Iff.mp (0 < q14) (¬Tropic.Good Mist.kit true true q14) q46 pos (Iff.mp q57 q58) :)
   let q63 : ℝ := Tropic.Op.sub Mist.kit q3 q5
   have q67 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 ε)) (Tropic.Op.leSub Mist.kit q12 ε) he
   have q68 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q11
   have q69 := @And.left (0 ≤ DFunLike.coe (World.v w) q11) (DFunLike.coe (World.v w) q11 = 0 ↔ q11 = 0) q68
   have q70 := fun (q66 : ¬Tropic.Good Mist.kit true false ε) => Mist.Rule.bridge_np q12 ε true q67 q66 q69
   have q72 := Tropic.Step.inv_good Mist.kit q14 q19 rfl true false
   have q73 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q10
   have q74 := @Iff.mp (Tropic.Good Mist.kit true false q16) (Tropic.Good Mist.kit true false q19) (Mist.Rule.eq_sign _ _ false q36) (And.left q73)
   have q76 := fun (q71 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q14 B true q47 q71 (Iff.mp q72 q74)
   have q77 := Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q70) (Classical.byContradiction q76)
   have q80 := @Mist.Abs.mul ℂ Complex.instField (World.v w) q10 q2
   have q81 := @Iff.mp (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q17) (Mist.Rule.eq_sign _ _ false q80) q69
   have q89 := Mist.Rule.bridge_lr q14 B false q47 (@Iff.mp _ _ q46 pos)
   have q90 := Tropic.spot_intro Mist.kit q20 9 (Tropic.Op.sub Mist.kit q15 (Real.log B)) 35 rfl rfl
   have q95 := fun (q93 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit ε B q5 rfl q44 q50 (Tropic.Step.sign_zero _ _ q77 q93)
   have q97 := fun (q1 : ¬q3 ≤ ε * B) => have q65 := (fun (q62 : Tropic.Good Mist.kit true true q63) => have q64 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q63) (Tropic.Op.leSub Mist.kit q3 q5) q62 :); (q1 q64 :) :); have q79 := (fun
     (q61 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_pn q3 q5 false q65 q77 (Tropic.Step.of_zero Mist.kit q3 true q61) :); have q84 := (fun (q55 : Tropic.Good Mist.kit true true q12) => have q82 := (@Iff.mp
     (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q17) (Mist.Rule.eq_sign _ _ true q80) q55 :); (Tropic.Step.prod_nz Mist.kit q16 q3 q17 (@Eq.refl ℝ q17) q60 q79 (Tropic.Step.sign_zero _ _ q81 q82) :) :);
     have q85 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q28 (Mist.Rule.bridge_lr q12 ε false q67 q84) :); have q86 := (Tropic.Step.prod_nz Mist.kit q16 q3 q17 rfl q60 q79 :); have q87 := (@Tropic.Step.of_zero.{0} Mist.kit q18 true
     (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q17) q86) :); have q88 := (Tropic.Lin.ofGood Mist.kit q20 true q9 true q18 (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro Mist.kit q20 13 q18 35 rfl rfl) q87 :);
     have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q90 q89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q88 :);
     have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q85 _ q91 :);
     (Tropic.Lin.finish Mist.kit q20 true q9 true (Tropic.Pack.spot (Nat.pow 35 5)) (@Tropic.spot_intro _ _ 5 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
        (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13))
        (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q92) 0 (@Tropic.checked _ q20 _ 35 rfl rfl)
        (Mist.Rule.bridge_s q3 q5 false q65 q95) :)
   exact Classical.byContradiction q97)

private theorem continue_system [NumberField F] [Finite σ] [Finite ι]
    (p : ι → MvPolynomial σ F) (r : ℝ) (hr : 0 < r) :
    ∃ ε, 0 < ε ∧ ∀ w z z', Respects F w ε z z' →
      (∀ j, w.v (z' j) ≤ 1) → (∀ i, aeval z (p i) = 0) →
      ∃ y, (∀ j, w.v (z' j - y j) < r) ∧ ∀ i, aeval y (p i) = 0 := by
  obtain ⟨δ, hδ, approx⟩ := approx_zero (algebraMap F ℂ) World.v (by
    intro x
    obtain ⟨c, hc⟩ := Slack.exists_majorant_v (le_alg F x.property)
    exact ⟨c.bound, fun w => (hc w).trans (c.le_bound w)⟩) p r hr
  let P i := (p i).map (algebraMap F ℂ)
  have mem i d : (P i).coeff d ∈ F := by
    rw [show (P i).coeff d = _ from coeff_map ..]
    exact ((p i).coeff d).property
  let coeff (a : Σ i, (P i).support) := (P a.1).coeff a.2
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v_finite (x := coeff)
    (fun a => le_alg F (mem a.1 a.2))
  obtain ⟨ε, hε, hsmall⟩ := exists_between (div_pos hδ c.bound_pos)
  refine ⟨ε, hε, fun w z z' h hz' hz => approx w z' hz' (fun i => ?_)⟩
  have ev (u : σ → ℂ) : (P i).eval u = eval₂Hom (algebraMap F ℂ) u (p i) := eval_map ..
  rw [← ev]
  refine (h.bound hε c.bound_pos (P i) (mem i) ?_ ((ev z).trans (hz i))).trans_lt
    ((lt_div_iff₀ c.bound_pos).mp hsmall)
  exact fun d hd => (hc w ⟨i, d, hd⟩).trans (c.le_bound w)

/-- Uniform transfer on the addition graph. -/
public theorem continue_graph (X : AV) [X.Standard] [NumberField F] (h : X.Defined F)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ ε, 0 < ε ∧ ∀ (w : World) [Mist.Ultra w.v] (u u' : Fin 3 → X.ι → ℂ),
      Respects F w ε (Function.uncurry u) (Function.uncurry u') →
      (∀ j, w.sup (u j) = 1) → (∀ j, w.sup (u' j) = 1) → Graph X u →
      ∃ t, (∀ j, w.sup (u' j - t j) < r) ∧ (∀ j, w.sup (t j) = 1) ∧ Graph X t := by
  obtain ⟨I, _, p, eqs⟩ := graph_equations X h
  obtain ⟨ε, hε, good⟩ := continue_system p r hr
  refine ⟨ε, hε, fun w _ u u' hrel hu hu' hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := good w _ _ hrel
    (fun j => (w.le_sup (u' j.1) j.2).trans (hu' j.1).le)
    ((eqs u (fun j => w.sup_pos.mp (by rw [hu]; exact one_pos))).mp hg)
  let t := Function.curry y
  have near j : w.sup (u' j - t j) < r := w.sup_lt hr fun i => hy (j, i)
  have unit j : w.sup (t j) = 1 := by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1
                                       let q2 := World.sup w (t j)
                                       let q3 : ℝ := Tropic.Step.one Mist.kit
                                       let q4 := World.sup w (u' j - t j)
                                       let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log r) (Real.log q4)
                                       let q6 := World.sup w (u' j)
                                       let q7 : ℝ := Tropic.Op.sup Mist.kit q4 q2
                                       let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                                       let q9 : ℝ := Tropic.Op.sup Mist.kit q4 q6
                                       let q10 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4)
                                                                                (Tropic.fork Mist.kit 2 (fun h => Real.log r) fun h => Real.log q6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q3) fun h =>
                                                                                Tropic.Op.sub Mist.kit (Real.log r) (Real.log q3)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) fun h => Real.log q7)))
                                                                                (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => q8)
                                         (Tropic.fork Mist.kit 10 (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q9) fun h =>
                                         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q7)
                                         (Real.log q2)))) }
                                       have q11 := Tropic.spot_intro Mist.kit q10 3 (Real.log q6) 21 rfl rfl
                                       have q12 := Tropic.spot_intro Mist.kit q10 4 (Real.log q3) 21 rfl rfl
                                       have q13 := Tropic.Lin.req _ _ _ _ q11 _ _ q12 (Mist.Rule.eq_log _ q3 (hu' j))
                                       have q14 := Tropic.spot_intro Mist.kit q10 1 (Real.log q4) 21 rfl rfl
                                       have q15 := Tropic.spot_intro Mist.kit q10 2 (Real.log r) 21 rfl rfl
                                       have q16 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q4)
                                       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 0 q5 21 rfl rfl) _ _ q14 _ _ q15 q16
                                       have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q13
                                       have q19 := Tropic.spot_intro Mist.kit q10 5 (Tropic.Op.sub Mist.kit (Real.log r) (Real.log q3)) 21 rfl rfl
                                       have q20 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q3)
                                       have q21 := Tropic.spot_intro Mist.kit q10 6 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) 21 rfl rfl
                                       have q22 := Tropic.spot_intro Mist.kit q10 7 (Real.log q7) 21 rfl rfl
                                       have q23 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q4)
                                       have q24 := Tropic.spot_intro Mist.kit q10 8 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) 21 rfl rfl
                                       have q25 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q7)
                                       have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q14 _ _ q22 q23) _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q22 _ _ q11 q25)
                                       have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q12 _ _ q15 q20) _ q26
                                       have q28 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q27)
                                       have q32 := fun (q29 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q4)) => have q30 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q4))
                                         (Tropic.Op.leSub Mist.kit r q4) q29 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q4 r) (near j) q30 :)
                                       have q33 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (u' j - t j)
                                       have q34 := @Iff.mp (r ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q3)) (Tropic.Op.leSub Mist.kit r q3) hr'
                                       have q35 := Mist.Rule.bridge_lr r q3 false q34 (Mist.Rule.bridge_pn r q4 false q32 q33)
                                       have q36 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q19 q35)
                                       have q38 := Tropic.spot_intro Mist.kit q10 10 (Real.log q2) 21 rfl rfl
                                       have q39 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                                       have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 9 q8 21 rfl rfl) _ _ q12 _ _ q38 q39
                                       have q41 := Tropic.spot_intro Mist.kit q10 15 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) 21 rfl rfl
                                       have q42 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q2)
                                       have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q38 _ _ q22 q42) _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q22 _ _ q11 q25)
                                       have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q13) _ q43
                                       have q47 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) (Tropic.Op.leSub Mist.kit q6 q7) (@And.left _ _ (@And.right _ _ (@World.sup_sub_ultra' w _
                                         (@Finite.of_fintype X.ι X.fin) qi1 _ _)))
                                       have q50 := fun (q48 : Tropic.Good Mist.kit true true q6) => have q49 := (Mist.Rule.bridge_nn r q3 true q34 (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 q3 _ (hu' j)) q48) :);
                                         (Mist.Rule.bridge_pn r q4 false q32 q33 q49 :)
                                       have q51 := Tropic.Lin.ofGood _ _ true q8 true _ _ q24 (Mist.Rule.bridge_lr q6 q7 false q47 q50)
                                       let q55 : ℝ := Tropic.Op.sub Mist.kit q2 q3
                                       have q59 := fun (q57 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn r q4 false q32 q33 (Mist.Rule.bridge_nn r q3 true q34 q57)
                                       have q61 := Tropic.spot_intro Mist.kit q10 14 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)) 21 rfl rfl
                                       have q62 := Tropic.spot_intro Mist.kit q10 12 (Real.log q9) 21 rfl rfl
                                       have q63 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q4)
                                       have q64 := Tropic.spot_intro Mist.kit q10 13 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) 21 rfl rfl
                                       have q65 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q9)
                                       have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q14 _ _ q62 q63) _ (Tropic.Lin.radd _ _ _ _ q64 _ _ q62 _ _ q38 q65)
                                       have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q12 _ _ q15 q20) _ q66
                                       have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q10 _ (@Tropic.Lin.rzNeg _ q10 _ q40) _ (Tropic.Lin.rzNeg _ _ _ q17)) _ q67
                                       have q71 := fun (q69 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit r q4)) => Iff.mp (Tropic.Op.ltNot Mist.kit q4 r) (near j) (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit r q4)
                                         (@Tropic.Step.sign_cover _ _ q69))
                                       have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q10 _ q40) _ (@Tropic.Lin.rzNeg _ q10 _ q13)
                                       have q75 := Tropic.spot_intro Mist.kit q10 11 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) 21 rfl rfl
                                       have q76 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q6)
                                       have q77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q75 _ _ q11 _ _ q62 q76) _ (Tropic.Lin.radd _ _ _ _ q64 _ _ q62 _ _ q38 q65)
                                       have q78 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q74 _ q77)
                                       have q79 := Mist.Rule.bridge_np q9 q6 false (Tropic.Op.maxY Mist.kit q4 q6) q50
                                       have q82 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q9)) (Tropic.Op.leSub Mist.kit q2 q9) (@And.right _ _ (@And.right _ _ (@World.sup_sub_ultra' w _
                                         (@Finite.of_fintype X.ι X.fin) qi1 _ _)))
                                       have q114 := Tropic.Lin.ofGood _ _ true q5 true _ _ q24 (Mist.Rule.bridge_lr q6 q7 false q47 q50)
                                       have q123 := fun (q1 : ¬q2 = 1) => have q111 := (fun (q37 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q4)) => have q45 := (Mist.Rule.bridge_eq _ _
                                         (Tropic.Op.maxComp Mist.kit q4 q2 q37) :); have q46 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) true q45 :); have q52 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q41 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _
                                         (Tropic.Lin.ofZero _ _ true q8 _ q44) _ q52 :); have q84 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q2 q37) :); have q88 := (fun (q83 : Tropic.Good Mist.kit true true q2) =>
                                         have q85 := (Mist.Rule.bridge_nn q6 q7 true q47 (Mist.Rule.bridge_nn q7 q2 true q84 q83) :); have q86 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q3)
                                         (Mist.Rule.eq_sign _ q3 true (hu' j)) q85 :); (Mist.Rule.bridge_pn r q4 false q32 q33 (Mist.Rule.bridge_nn r q3 true q34 q86) :) :); have q89 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q64
                                         (Mist.Rule.bridge_lr q2 q9 false q82 q88) :); have q104 := (fun (q60 : ¬Tropic.Good Mist.kit true true q8) => have q92 := (fun (q73 : ¬Tropic.Good Mist.kit false false
                                         (Tropic.Op.sub Mist.kit q9 q4)) => have q80 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q6 q73) :); have q81 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q75
                                         (Mist.Rule.bridge_lr q9 q6 false q80 q79) :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q81 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 13))) q89 :); (Tropic.Lin.finish Mist.kit q10 true q8 true (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro Mist.kit q10 9 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot
                                         (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 13))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q90) 0 (@Tropic.checked _ q10 _ 21 rfl rfl) q60 :) :); have q93 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q92) :);
                                         have q95 := (fun (q72 : Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_np q9 q6 false (Tropic.Op.maxY Mist.kit q4 q6) q50 (Mist.Rule.bridge_nn q9 q4 true q93 q72) :);
                                         have q96 := (Mist.Rule.bridge_l r q4 false (Classical.byContradiction q71) q95 :); have q97 := (Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro Mist.kit q10 0 q5 21 rfl rfl) q96 :);
                                         have q98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q68) (Tropic.Pack.spot (Nat.pow 21 0)) q97 :); have q99 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q92) :);
                                         have q100 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)) true q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 14))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q61 q100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q89 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q19 q35) _ q101 :); (Tropic.Lin.finish Mist.kit q10 true q8 true (Tropic.Pack.spot (Nat.pow 21 9))
                                         (Tropic.spot_intro Mist.kit q10 9 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                         (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
                                         (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 1)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 10))))))) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q102) 0 (@Tropic.checked _ q10 _ 21 rfl rfl) q60 :) :); have q106 := (fun
                                         (q56 : ¬Tropic.Good Mist.kit true true q55) => Mist.Rule.bridge_s _ _ false q56 q59 (Classical.byContradiction q104) :); have q109 := (fun (q54 : Tropic.Good Mist.kit true false q55) =>
                                         have q107 := (Tropic.Step.sign_zero _ _ q54 (Classical.byContradiction q106) :); have q108 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q55) (Tropic.Op.eqSub Mist.kit q2 q3) q107 :);
                                         (q1 q108 :) :); (Tropic.Lin.finish Mist.kit q10 true q8 false (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro Mist.kit q10 9 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 10)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) q53 0 (@Tropic.checked _ q10 _ 21 rfl rfl)
                                         (Mist.Rule.bridge_sr q2 q3 false q109 q88) :) :); have q112 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q111) :); have q113 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                         (Real.log q7) (Real.log q4)) true q112 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 q113) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 21 8))) q114 :); have q117 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q111) :); have q121 := (fun (q116 : Tropic.Good Mist.kit true true q4) =>
                                         have q118 := (Mist.Rule.bridge_nn q6 q7 true q47 (Mist.Rule.bridge_nn q7 q4 true q117 q116) :); have q119 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q3)
                                         (Mist.Rule.eq_sign _ q3 true (hu' j)) q118 :); (Mist.Rule.bridge_pn r q4 false q32 q33 (Mist.Rule.bridge_nn r q3 true q34 q119) :) :);
                                         (Tropic.Lin.finish Mist.kit q10 true q5 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
                                            (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 1)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 21 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q115) 0 (@Tropic.checked _ q10 _ 21 rfl rfl) (Mist.Rule.bridge_s r q4 false q32 q121) :)
                                       exact Classical.byContradiction q123)
  exact ⟨t, near, unit, (eqs t (fun j => w.sup_pos.mp (by rw [unit]; exact one_pos))).mpr hy'⟩

end SAV.Trap
