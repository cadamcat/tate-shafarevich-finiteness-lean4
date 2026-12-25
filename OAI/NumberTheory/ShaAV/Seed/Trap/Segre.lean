-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Graph
public import OAI.NumberTheory.ShaAV.Metric.Size

/-!
# Two estimates for Segre coordinates

The locally constructed sections of the auxiliary construction form an array
factoring pointwise as a product of coordinate arrays on X up to scalar.
We show

* A lower bound on the minors of two such arrays in terms of their norms and
  chordal distance in *any one* of the factors.
* Norm comparison of any linear combination with its re-expression on primitive
  representatives of the points, by a multilinear polynomial with the same
  coefficients.
-/

@[expose] public section

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {σ : Type} [Fintype σ] {X : PV}

/-- Segre array of a tuple of points, up to scalar. -/
def Segre (X : PV) (x : σ → X) (f : (σ → X.ι) → ℂ) : Prop :=
  ∃ c : ℂ, ∀ i, f i = c * ∏ s, X.coord (x s) (i s)

variable {x y : σ → X} {f g : (σ → X.ι) → ℂ}

namespace Segre

private theorem slice [DecidableEq σ] (hf : Segre X x f) (i : σ → X.ι) (s : σ) :
    ∃ c : ℂ, ∀ j, f (Function.update i s j) = X.coord (x s) j * c := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * ∏ t ∈ Finset.univ.erase s, X.coord (x t) (i t), fun j => ?_⟩
  rw [ha, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self,
    mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl fun t ht => by
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

set_option maxHeartbeats 4000000 in
/-- A minor witnessing projective separation in any factor. -/
theorem wedge (w : World) [Mist.Ultra w.v] (hf : Segre X x f) (hg : Segre X y g)
    (s : σ) :
    ∃ m n, X.chord w (x s) (y s) * w.sup f * w.sup g ≤
      w.v (f m * g n - f n * g m) := by
  classical
  have : Nonempty X.ι := ⟨X.lead (x s)⟩
  obtain ⟨i, hi⟩ := w.exists_eq_sup f
  obtain ⟨k, hk⟩ := w.exists_eq_sup g
  obtain ⟨⟨j, l⟩, hj⟩ := w.exists_eq_sup (fun p : X.ι × X.ι =>
    X.coord (x s) p.1 * X.coord (y s) p.2 - X.coord (x s) p.2 * X.coord (y s) p.1)
  let D := X.coord (x s) j * X.coord (y s) l - X.coord (x s) l * X.coord (y s) j
  change w.v D = w.wedge (X.coord (x s)) (X.coord (y s)) at hj
  obtain ⟨a, ha⟩ := hf.slice k s
  obtain ⟨b, hb⟩ := hg.slice k s
  have peak := hb (k s)
  rw [Function.update_eq_self] at peak
  let minor p := f i * g (Function.update k s p) - f (Function.update k s p) * g i
  by_contra! bad
  have bad' p : w.v (minor p) < X.chord w (x s) (y s) * w.sup f * w.sup g :=
    bad _ _
  have eq : D * f i * b =
      X.coord (x s) j * minor l - X.coord (x s) l * minor j := by
    unfold D minor
    rw [ha, ha, hb, hb]
    ring
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q3 := X.coord (x s) j * minor l
   let q4 := X.coord (x s) l * minor j
   let q5 := DFunLike.coe (World.v w) q3
   let q6 := DFunLike.coe (World.v w) (f i)
   let q7 := World.sup w f
   let q8 := DFunLike.coe (World.v w) (g k)
   let q9 := World.sup w g
   let q10 := DFunLike.coe (World.v w) D
   let q11 := World.wedge w (X.coord (x s)) (X.coord (y s))
   let q12 := DFunLike.coe (World.v w) (X.coord (y s) (k s) * b)
   let q13 := DFunLike.coe (World.v w) (D * f i * b)
   let q14 := DFunLike.coe (World.v w) (q3 - q4)
   let q15 := Real.log q14
   let q16 := PV.size X w (x s)
   let q17 := Real.log q16
   let q18 := PV.size X w (y s)
   let q19 := Real.log q18
   let q20 : ℝ := Tropic.Op.mul Mist.kit q16 q18
   let q21 : ℝ := Tropic.Op.inv Mist.kit q20
   let q22 : ℝ := Tropic.Op.add Mist.kit (Real.log q11) (Real.log q21)
   let q23 : ℝ := Tropic.Op.div Mist.kit q11 q20
   let q24 := Real.log q23
   let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
   let q26 : ℝ := Tropic.Op.add Mist.kit q24 (Real.log q7)
   let q27 : ℝ := Tropic.Op.mul Mist.kit q23 q7
   let q28 := Real.log q27
   let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
   let q30 : ℝ := Tropic.Op.add Mist.kit q28 (Real.log q9)
   let q31 : ℝ := Tropic.Op.mul Mist.kit q27 q9
   let q32 := Real.log q31
   let q33 : ℝ := Tropic.Op.sub Mist.kit q30 q32
   let q34 := DFunLike.coe (World.v w) (minor l)
   let q35 := Real.log q34
   let q36 : ℝ := Tropic.Op.sub Mist.kit q32 q35
   let q37 := DFunLike.coe (World.v w) (X.coord (y s) (k s))
   let q38 := Real.log q37
   let q39 := DFunLike.coe (World.v w) b
   let q40 : ℝ := Tropic.Op.mul Mist.kit q37 q39
   let q41 := DFunLike.coe (World.v w) (D * f i)
   let q42 : ℝ := Tropic.Op.mul Mist.kit q41 q39
   let q43 := Real.log q5
   let q44 : ℝ := Tropic.Op.mul Mist.kit q10 q6
   let q45 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q6)) (Real.log q44)
   let q46 := DFunLike.coe (World.v w) (X.coord (x s) j)
   let q47 := Real.log q46
   let q48 : ℝ := Tropic.Op.mul Mist.kit q46 q34
   let q49 := DFunLike.coe (World.v w) (minor j)
   let q50 := Real.log q49
   let q51 : ℝ := Tropic.Op.sub Mist.kit q32 q50
   let q52 := DFunLike.coe (World.v w) q4
   let q53 := Real.log q52
   let q54 : ℝ := Tropic.Op.sub Mist.kit q53 q15
   let q55 := DFunLike.coe (World.v w) (X.coord (x s) l)
   let q56 := Real.log q55
   let q57 : ℝ := Tropic.Op.mul Mist.kit q55 q49
   let q58 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q56 q50) (Real.log q57)
   let q59 : (Tropic.Basis Mist.kit) := { base := 95, env := Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) (Tropic.fork Mist.kit 1 (fun h =>
                                            Real.log q7) fun h => Real.log q8)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q9) fun h => Real.log q10) (Tropic.fork Mist.kit 5 (fun h => Real.log q11) fun h =>
                                            Real.log q12))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q13) (Tropic.fork Mist.kit 8 (fun h => q15) fun h => q17)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10
                                            (fun h => q19) fun h => Tropic.Op.add Mist.kit q17 q19) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 q19) (Real.log q20)) fun h => Real.log q20))))
                                            (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Real.log q21) (Tropic.fork Mist.kit 15 (fun h => Tropic.Step.zero Mist.kit) fun h => q22))
                                            (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q25) fun h => q24) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => q29))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 21 (fun h =>
                                            q28) (Tropic.fork Mist.kit 22 (fun h => q30) fun h => q33)) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q32) fun h => q36) (Tropic.fork Mist.kit 26 (fun h => q35) fun h => q38)))))
                                            (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (fun h => Real.log q39) (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.add Mist.kit q38
     (Real.log q39)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q38 (Real.log q39)) (Real.log q40))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Real.log q40) fun h => Real.log q41) (Tropic.fork Mist.kit 33
     (fun h => Tropic.Op.add Mist.kit (Real.log q41) (Real.log q39)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q41) (Real.log q39)) (Real.log q42)))) (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 35 (fun h =>
     Real.log q42) (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.sub Mist.kit q15 q43) fun h => q43)) (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit q38 q19) fun h => Tropic.Op.add Mist.kit (Real.log q10)
     (Real.log q6)) (Tropic.fork Mist.kit 40 (fun h => q45) fun h => Real.log q44)))) (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => q47) (Tropic.fork Mist.kit 43 (fun h =>
     Tropic.Op.add Mist.kit q47 q35) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q47 q35) (Real.log q48))) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => Real.log q48) fun h => Tropic.Op.sub Mist.kit q47 q17)
     (Tropic.fork Mist.kit 47 (fun h => q51) fun h => q50))) (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (fun h => q54) (Tropic.fork Mist.kit 50 (fun h => q53) fun h => q56)) (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h =>
     Tropic.Op.add Mist.kit q56 q50) fun h => q58) (Tropic.fork Mist.kit 54 (fun h => Real.log q57) fun h => Tropic.Op.sub Mist.kit q56 q17))))) }
   have q60 := Tropic.spot_intro Mist.kit q59 0 (Real.log q6) 95 rfl rfl
   have q61 := Tropic.spot_intro Mist.kit q59 1 (Real.log q7) 95 rfl rfl
   have q62 := Tropic.Lin.req _ _ _ _ q60 _ _ q61 (Mist.Rule.eq_log _ _ hi)
   have q63 := Tropic.spot_intro Mist.kit q59 2 (Real.log q8) 95 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit q59 3 (Real.log q9) 95 rfl rfl
   have q65 := Tropic.Lin.req _ _ _ _ q63 _ _ q64 (Mist.Rule.eq_log _ _ hk)
   have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.req _ q59 _ _ (@Tropic.spot_intro _ q59 4 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 5 _ 95 rfl rfl) (@Mist.Rule.eq_log q10 q11 hj))
   have q67 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q59 _ _ q63 _ _ (@Tropic.spot_intro _ q59 6 _ 95 rfl rfl) (@Mist.Rule.eq_log q8 q12 (@congrArg _ ℝ _ _ _ peak)))
   have q68 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q59 _ _ (@Tropic.spot_intro _ q59 7 _ 95 rfl rfl) q15 _ (@Tropic.spot_intro _ q59 8 q15 95 rfl rfl) (@Mist.Rule.eq_log q13 q14 (@congrArg _ ℝ _ _ _ eq)))
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q59 _ (@Tropic.Lin.radd _ q59 q17 _ (@Tropic.spot_intro _ q59 9 q17 95 rfl rfl) q19 _ (@Tropic.spot_intro _ q59 10 q19 95 rfl rfl) _ _
     (@Tropic.spot_intro _ q59 11 _ 95 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 12 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 13 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 11 _ 95 rfl rfl)
     (@Tropic.Op.subRow _ _ _))
   have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q68) _ q69
   have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q66) _ q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q59 _ (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 14 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 13 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 15 _ 95 rfl rfl)
     (@Mist.Rule.log_inv q20))) _ (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 5 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 14 _ 95 rfl rfl) q22 _ (@Tropic.spot_intro _ q59 16 q22 95 rfl rfl) rfl)
   have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q59 18 q24 95 rfl rfl) _ _ q61 _ _ (Tropic.spot_intro Mist.kit q59 19 q26 95 rfl rfl) rfl
   have q74 := Tropic.Lin.radd Mist.kit q59 q25 (Tropic.Pack.spot (Nat.pow 95 17)) (Tropic.spot_intro Mist.kit q59 17 q25 95 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 95 18)) (Tropic.spot_intro Mist.kit q59 18 q24 95 rfl rfl) q22
     (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.spot_intro Mist.kit q59 16 q22 95 rfl rfl) (Tropic.Op.subRow Mist.kit q22 q24)
   have q75 := Tropic.Lin.rzNeg Mist.kit q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 17)) (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 16)))) q74
   have q76 := Tropic.Lin.rzPlus _ _ _ q72 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q73)
   have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q59 21 q28 95 rfl rfl) _ _ q64 _ _ (Tropic.spot_intro Mist.kit q59 22 q30 95 rfl rfl) rfl
   have q78 := Tropic.Lin.radd Mist.kit q59 q29 (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.spot_intro Mist.kit q59 20 q29 95 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 95 21)) (Tropic.spot_intro Mist.kit q59 21 q28 95 rfl rfl) q26
     (Tropic.Pack.spot (Nat.pow 95 19)) (Tropic.spot_intro Mist.kit q59 19 q26 95 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q28)
   have q79 := Tropic.Lin.rzNeg Mist.kit q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19)))) q78
   have q80 := Tropic.Lin.radd Mist.kit q59 q33 (Tropic.Pack.spot (Nat.pow 95 23)) (Tropic.spot_intro Mist.kit q59 23 q33 95 rfl rfl) q32 (Tropic.Pack.spot (Nat.pow 95 24)) (Tropic.spot_intro Mist.kit q59 24 q32 95 rfl rfl) q30
     (Tropic.Pack.spot (Nat.pow 95 22)) (Tropic.spot_intro Mist.kit q59 22 q30 95 rfl rfl) (Tropic.Op.subRow Mist.kit q30 q32)
   have q81 := Tropic.Lin.rzNeg Mist.kit q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 23)) (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22)))) q80
   have q82 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q59 25 q36 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 26 q35 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 24 q32 95 rfl rfl) (Tropic.Op.subRow Mist.kit q32 q35)
   have q83 := Tropic.Lin.rzPlus _ _ _ q81 _ (Tropic.Lin.rzNeg _ _ _ q82)
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q79 _ q77) _ q83
   have q85 := Tropic.Lin.rzPlus _ _ _ q71 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q84)
   have q86 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q59 _ _ (@Tropic.spot_intro _ q59 6 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 31 _ 95 rfl rfl) (@Mist.Rule.eq_log q12 q40 (@Mist.Abs.mul _ _ _ _ b)))
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q59 _ (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 30 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 31 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 29 _ 95 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q86
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q59 q38 _ (@Tropic.spot_intro _ q59 27 q38 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 28 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 29 _ 95 rfl rfl) rfl) _ q87
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q59 _ (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 32 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 28 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 33 _ 95 rfl rfl) rfl)) _
     (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 34 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 35 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 33 _ 95 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q90 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (D * f i) b
   have q91 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q59 7 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 35 _ 95 rfl rfl) (Mist.Rule.eq_log _ _ q90)
   have q92 := Tropic.spot_intro Mist.kit q59 36 (Tropic.Op.sub Mist.kit q15 q43) 95 rfl rfl
   have q93 := Tropic.Lin.radd _ _ _ _ q92 _ _ (Tropic.spot_intro Mist.kit q59 37 q43 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 8 q15 95 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q43)
   have q94 := Tropic.Lin.rzPlus _ _ _ q89 _ (Tropic.Lin.rzPlus _ _ _ q91 _ q93)
   have q95 := Tropic.spot_intro Mist.kit q59 38 (Tropic.Op.sub Mist.kit q38 q19) 95 rfl rfl
   have q96 := Tropic.Lin.radd _ _ _ _ q95 _ _ (Tropic.spot_intro Mist.kit q59 10 q19 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 27 q38 95 rfl rfl) (Tropic.Op.subRow Mist.kit q38 q19)
   have q97 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 4 _ 95 rfl rfl) _ _ q60 _ _ (@Tropic.spot_intro _ q59 39 _ 95 rfl rfl) rfl)
   have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q59 q45 _ (@Tropic.spot_intro _ q59 40 q45 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 41 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 39 _ 95 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q59 _ _ (@Tropic.spot_intro _ q59 32 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 41 _ 95 rfl rfl) (@Mist.Rule.eq_log q41 q44 (@Mist.Abs.mul _ _ _ D _)))
   have q99 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q96 _ q97) _ q98
   have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q59 q47 _ (@Tropic.spot_intro _ q59 42 q47 95 rfl rfl) q35 _ (Tropic.spot_intro Mist.kit q59 26 q35 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 43 _ 95 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q59 _ (@Tropic.Lin.radd _ q59 _ _ (@Tropic.spot_intro _ q59 44 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 45 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 43 _ 95 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q101 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q59 q43 _ (Tropic.spot_intro Mist.kit q59 37 q43 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 45 _ 95 rfl rfl) (@Mist.Rule.eq_log q5 q48 (@Mist.Abs.mul _ _ _ _ _)))
   have q102 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q59 46 _ 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 9 q17 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 42 q47 95 rfl rfl) (Tropic.Op.subRow Mist.kit q47 q17)
   have q103 := Tropic.Lin.rzPlus _ _ _ q100 _ (Tropic.Lin.rzPlus _ _ _ q101 _ q102)
   have q104 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q88 _ q94) _ (Tropic.Lin.rzPlus _ _ _ q99 _ q103)
   have q105 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q104)
   have q106 := Tropic.spot_intro Mist.kit q59 15 (Tropic.Step.zero Mist.kit) 95 rfl rfl
   have q107 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   let q110 : ℝ := Tropic.Op.sub Mist.kit q31 q34
   let q112 := PV.chord X w (x s) (y s) * q7 * q9
   have q114 := fun (q109 : Tropic.Good Mist.kit true true q110) => have q111 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q110) (Tropic.Op.leSub Mist.kit q31 q34) q109 :);
     (@Iff.mp (q34 < q112) _ (Tropic.Op.ltNot Mist.kit q34 q31) (bad' l) q111 :)
   have q115 := Tropic.Step.inv_good Mist.kit q20 q21 (@Eq.refl ℝ q21) true true
   let q117 := DFunLike.coe (World.v w) (X.coord (y s) j)
   have q118 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q117 q18)) (Tropic.Op.leSub Mist.kit q117 q18) (@And.left _ _ (@PV.le_size' X w _ j))
   have q119 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord (y s) j)
   have q121 := fun (q116 : ¬Tropic.Good Mist.kit true false q18) => Mist.Rule.bridge_np q117 q18 true q118 q116 (And.left q119)
   have q123 := @Iff.mp (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q11) (Mist.Rule.eq_sign _ _ false hj) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q126 := @Pi.finite _ _ (@Finite.of_fintype σ qi1) (fun (q125 : σ) => @Finite.of_fintype X.ι X.fin)
   have q128 := @congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) peak
   have q129 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord (y s) (k s)) b
   have q130 := Tropic.Step.prod_sign Mist.kit q37 q39 q40 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ b))
   have q131 := @Iff.mpr (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q40) (Mist.Rule.eq_sign _ _ false q129) q130
   have q132 := @Iff.mpr (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q12) (Mist.Rule.eq_sign _ _ false q128) q131
   have q133 := @Iff.mp (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q9) (Mist.Rule.eq_sign _ _ false hk) q132
   have q136 := fun (q108 : Tropic.Good Mist.kit false false q16) => have q122 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q108) (Classical.byContradiction q121) :);
     have q124 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q11 q20) _ _ q123 (Iff.mpr q115 q122) :); have q127 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q124 (@World.sup_nonneg w _ q126 f) :);
     have q134 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q127 q133 :); (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q134 :)
   have q138 := Tropic.Step.inv_good Mist.kit q20 q21 (@Eq.refl ℝ q21) true false
   have q140 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q55 q16)) (Tropic.Op.leSub Mist.kit q55 q16) (@And.left _ _ (@PV.le_size' X w _ l))
   have q141 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord (x s) l)
   have q143 := fun (q139 : ¬Tropic.Good Mist.kit true false q16) => Mist.Rule.bridge_np q55 q16 true q140 q139 (And.left q141)
   have q144 := Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Classical.byContradiction q143) (Classical.byContradiction q121)
   have q145 := Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q11 q20) _ _ q123 (Iff.mpr q138 q144)
   have q146 := Tropic.Step.prod_sign _ _ _ _ rfl false false q145 (@World.sup_nonneg w _ q126 f)
   have q147 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q37 q18)) (Tropic.Op.leSub Mist.kit q37 q18) (@And.left _ _ (@PV.le_size' X w _ _))
   have q155 := fun (q137 : Tropic.Good Mist.kit false false q18) => have q148 := (Mist.Rule.bridge_nn q37 q18 true q147 (Tropic.Step.of_zero Mist.kit q18 true q137) :);
     have q149 := (Tropic.Step.prod_sign Mist.kit q37 q39 q40 rfl true false q148 (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) :); have q150 := (@Iff.mpr (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q40)
     (Mist.Rule.eq_sign _ _ true q129) q149 :); have q151 := (@Iff.mpr (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q128) q150 :); have q152 := (@Iff.mp
     (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true hk) q151 :); have q153 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q146 q152 :);
     (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q153 :)
   have q156 := Tropic.Step.prod_nz Mist.kit q16 q18 q20 rfl q136 q155
   have q157 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 q19) (Real.log q20)) true (Mist.Rule.log_mul _ _ _ rfl q156)
   have q158 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (@Tropic.spot_intro _ q59 12 _ 95 rfl rfl) q157
   have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q106 q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))) q158
   have q165 := fun (q160 : Tropic.Good Mist.kit false false q11) => have q161 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q11 q20) _ _ (Tropic.Step.of_zero Mist.kit q11 true q160) (Iff.mpr q138 q144) :);
     have q162 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q161 (@World.sup_nonneg w _ q126 f) :); have q163 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q162 q133 :);
     (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q163 :)
   have q167 := Tropic.Step.inv_good Mist.kit q20 q21 (@Eq.refl ℝ q21) false false
   have q169 := fun (q166 : Tropic.Good Mist.kit false false q21) => Tropic.Step.prod_nz Mist.kit q16 q18 q20 (@Eq.refl ℝ q20) q136 q155 (Iff.mp q167 q166)
   have q170 := Tropic.Step.prod_nz Mist.kit q11 q21 q23 (Tropic.Op.divRow Mist.kit q11 q20) q165 q169
   have q171 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q11 q20) q170
   have q172 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro Mist.kit q59 17 q25 95 rfl rfl) (Tropic.Step.of_zero Mist.kit q25 false q171)
   have q177 := fun (q173 : Tropic.Good Mist.kit false false q7) => have q174 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q145 (Tropic.Step.of_zero Mist.kit q7 true q173) :);
     have q175 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q174 q133 :); (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q175 :)
   have q178 := Tropic.Step.prod_nz Mist.kit q23 q7 q27 (@Eq.refl ℝ q27) q170 q177
   have q179 := Tropic.Step.of_zero Mist.kit q29 false (Mist.Rule.log_mul _ _ _ rfl q178)
   have q180 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro Mist.kit q59 20 q29 95 rfl rfl) q179
   have q184 := fun (q181 : Tropic.Good Mist.kit false false q9) => have q182 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q146 (Tropic.Step.of_zero Mist.kit q9 true q181) :);
     (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q182 :)
   have q185 := Tropic.Step.prod_nz Mist.kit q27 q9 q31 (@Eq.refl ℝ q31) q178 q184
   have q186 := Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.log_mul _ _ _ rfl q185)
   have q187 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro Mist.kit q59 23 q33 95 rfl rfl) q186
   have q188 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 20)) q180 (Tropic.Pack.spot (Nat.pow 95 23)) q187
   have q189 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 17)) q172 _ q188
   have q190 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q159) _ q189
   have q198 := fun (q191 : Tropic.Good Mist.kit false false q37) => have q192 := (Tropic.Step.prod_sign _ _ q39 q40 rfl _ false (Tropic.Step.of_zero Mist.kit q37 true q191) (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) :);
     have q193 := (@Iff.mpr (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q40) (Mist.Rule.eq_sign _ _ true q129) q192 :); have q194 := (@Iff.mpr (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q12)
     (Mist.Rule.eq_sign _ _ true q128) q193 :); have q195 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true hk) q194 :);
     have q196 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q146 q195 :); (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q196 :)
   have q206 := fun (q199 : Tropic.Good Mist.kit false false q39) => have q200 := (Tropic.Step.prod_sign _ q37 _ q40 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q39 true q199) :);
     have q201 := (@Iff.mpr (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q40) (Mist.Rule.eq_sign _ _ true q129) q200 :); have q202 := (@Iff.mpr (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q12)
     (Mist.Rule.eq_sign _ _ true q128) q201 :); have q203 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true hk) q202 :);
     have q204 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q146 q203 :); (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q204 :)
   have q207 := Tropic.Step.prod_nz Mist.kit q37 q39 q40 rfl q198 q206
   have q208 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q38 (Real.log q39)) (Real.log q40)) false (Mist.Rule.log_mul _ _ _ rfl q207)
   have q209 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (@Tropic.spot_intro _ q59 30 _ 95 rfl rfl) q208
   have q217 := fun (q211 : Tropic.Good Mist.kit false false q10) => have q212 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ _ true hj)
     (Tropic.Step.of_zero Mist.kit q10 true q211) :); have q213 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q11 q20) _ _ q212 (Iff.mpr q138 q144) :); have q214 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q213
     (@World.sup_nonneg w _ q126 f) :); have q215 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q214 q133 :); (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q215 :)
   have q223 := fun (q218 : Tropic.Good Mist.kit false false q6) => have q219 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q7) (Mist.Rule.eq_sign _ _ true hi)
     (Tropic.Step.of_zero Mist.kit q6 true q218) :); have q220 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q27) false _ q145 q219 :); have q221 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q220 q133 :);
     (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q221 :)
   have q224 := @Mist.Abs.mul ℂ Complex.instField (World.v w) D (f i)
   have q225 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (D * f i)
   have q226 := @Iff.mp (Tropic.Good Mist.kit true false q41) (Tropic.Good Mist.kit true false q44) (Mist.Rule.eq_sign _ _ false q224) (And.left q225)
   have q229 := fun (q210 : Tropic.Good Mist.kit false false q41) => have q227 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q44) (Mist.Rule.eq_sign _ _ true q224)
     (Tropic.Step.of_zero Mist.kit q41 true q210) :); (Tropic.Step.prod_nz Mist.kit q10 q6 q44 (@Eq.refl ℝ q44) q217 q223 (Tropic.Step.sign_zero _ _ q226 q227) :)
   have q230 := Tropic.Step.prod_nz Mist.kit q41 q39 q42 rfl q229 q206
   have q231 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q41) (Real.log q39)) (Real.log q42)) true (Mist.Rule.log_mul _ _ _ rfl q230)
   have q232 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (@Tropic.spot_intro _ q59 34 _ 95 rfl rfl) q231
   have q234 := Tropic.Step.prod_sign Mist.kit q41 q39 q42 rfl false false (And.left q225) (@And.left _ _ (@Mist.Abs.basic _ _ _ b))
   have q235 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) eq)
   have q239 := fun (q233 : Tropic.Good Mist.kit true true q14) => have q236 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) q235 q233 :); have q237 := (@Iff.mp (Tropic.Good Mist.kit true true q13)
     (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q90) q236 :); (Tropic.Step.prod_nz Mist.kit q41 q39 q42 rfl q229 q206 (Tropic.Step.sign_zero _ _ q234 q237) :)
   have q251 := fun (q244 : Tropic.Good Mist.kit true true q37) => have q245 := (Tropic.Step.prod_sign _ _ q39 q40 rfl _ false q244 (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) :); have q246 := (@Iff.mpr (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q40) (Mist.Rule.eq_sign _ _ true q129) q245 :); have q247 := (@Iff.mpr (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q128) q246 :);
     have q248 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true hk) q247 :); have q249 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q146 q248 :);
     (Mist.Rule.bridge_pn q31 q34 false q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q249 :)
   have q252 := Tropic.Lin.ofGood _ _ true q36 true _ _ q95 (Mist.Rule.bridge_lr q37 q18 false q147 q251)
   have q253 := Tropic.Step.prod_nz Mist.kit q10 q6 q44 rfl q217 q223
   have q254 := Tropic.Step.of_zero Mist.kit q45 true (Mist.Rule.log_mul _ _ _ rfl q253)
   have q255 := Tropic.Lin.ofGood Mist.kit q59 true q36 true q45 (Tropic.Pack.spot (Nat.pow 95 40)) (Tropic.spot_intro Mist.kit q59 40 q45 95 rfl rfl) q254
   have q256 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) q252 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40))) q255
   have q258 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord (x s) j) (minor l)
   have q282 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q46 q16)) (Tropic.Op.leSub Mist.kit q46 q16) (@And.left _ _ (@PV.le_size' X w _ j))
   have q294 := fun (q2 : DFunLike.coe (World.v w) (q3 - q4) ≤ q5) => have q240 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q5)) (Tropic.Op.leSub Mist.kit q14 q5) q2 :);
     have q241 := (Tropic.Lin.ofGood _ _ true q36 true _ _ q92 (Mist.Rule.bridge_lr q14 q5 false q240 q239) :); have q242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 34))) q232 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 36))) q241 :); have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 30)) q209 _ q242 :); have q264 := (fun (q257 : Tropic.Good Mist.kit false false q46) =>
     have q259 := (Tropic.Step.prod_sign _ _ q34 q48 rfl _ false (Tropic.Step.of_zero Mist.kit q46 true q257) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q260 := (@Iff.mpr (Tropic.Good Mist.kit true true q5)
     (Tropic.Good Mist.kit true true q48) (Mist.Rule.eq_sign _ _ true q258) q259 :); have q261 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) q235 (Mist.Rule.bridge_nn q14 q5 true q240 q260) :);
     have q262 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q90) q261 :); (Tropic.Step.prod_nz Mist.kit q41 q39 q42 rfl q229 q206
     (Tropic.Step.sign_zero _ _ q234 q262) :) :); have q271 := (fun (q265 : Tropic.Good Mist.kit false false q34) => have q266 := (Tropic.Step.prod_sign _ q46 _ q48 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     (Tropic.Step.of_zero Mist.kit q34 true q265) :); have q267 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q48) (Mist.Rule.eq_sign _ _ true q258) q266 :); have q268 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) q235 (Mist.Rule.bridge_nn q14 q5 true q240 q267) :); have q269 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q42)
     (Mist.Rule.eq_sign _ _ true q90) q268 :); (Tropic.Step.prod_nz Mist.kit q41 q39 q42 rfl q229 q206 (Tropic.Step.sign_zero _ _ q234 q269) :) :); have q272 := (Tropic.Step.prod_nz Mist.kit q46 q34 q48 rfl q264 q271 :);
     have q273 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q47 q35) (Real.log q48)) false (Mist.Rule.log_mul _ _ _ rfl q272) :); have q274 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _
     (@Tropic.spot_intro _ q59 44 _ 95 rfl rfl) q273 :); have q281 := (fun (q275 : Tropic.Good Mist.kit true true q46) => have q276 := (Tropic.Step.prod_sign _ _ q34 q48 rfl _ false q275 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
     have q277 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q48) (Mist.Rule.eq_sign _ _ true q258) q276 :); have q278 := (@Iff.mpr (Tropic.Good Mist.kit true true q13)
     (Tropic.Good Mist.kit true true q14) q235 (Mist.Rule.bridge_nn q14 q5 true q240 q277) :); have q279 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q90) q278 :);
     (Tropic.Step.prod_nz Mist.kit q41 q39 q42 rfl q229 q206 (Tropic.Step.sign_zero _ _ q234 q279) :) :); have q283 := (Tropic.Lin.ofGood _ _ true q36 true _ _ (@Tropic.spot_intro _ q59 46 _ 95 rfl rfl)
     (Mist.Rule.bridge_lr q46 q16 false q282 q281) :); have q284 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 44)) q274 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 46))) q283 :);
     have q285 := (Tropic.Lin.plus _ _ _ _ _ q243 _ (Tropic.Lin.plus _ _ _ _ _ q256 _ q284) :); have q292 := (fun (q286 : Tropic.Good Mist.kit true true q34) => have q287 := (Tropic.Step.prod_sign _ q46 _ q48 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q286 :); have q288 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q48) (Mist.Rule.eq_sign _ _ true q258) q287 :); have q289 := (@Iff.mpr (Tropic.Good Mist.kit true true q13)
     (Tropic.Good Mist.kit true true q14) q235 (Mist.Rule.bridge_nn q14 q5 true q240 q288) :); have q290 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q90) q289 :);
     (Tropic.Step.prod_nz Mist.kit q41 q39 q42 rfl q229 q206 (Tropic.Step.sign_zero _ _ q234 q290) :) :);
     (Tropic.Lin.finish Mist.kit q59 true q36 true (Tropic.Pack.spot (Nat.pow 95 25)) (@Tropic.spot_intro _ _ 25 _ 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 2)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 95 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 2))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 9)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 12))
        (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 95 14)) (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.Pack.spot (Nat.pow 95 14))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 95 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 17)) (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 95 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 18)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 95 21)) (Tropic.Pack.spot (Nat.pow 95 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 23))
        (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 25)) (Tropic.Pack.spot (Nat.pow 95 26)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 24))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 27)) (Tropic.Pack.spot (Nat.pow 95 28)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 95 29))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 31))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 95 34)) (Tropic.Pack.spot (Nat.pow 95 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 7)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 95 35)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 36)) (Tropic.Pack.spot (Nat.pow 95 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 27)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 4)) (Tropic.Pack.spot (Nat.pow 95 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 40))
        (Tropic.Pack.spot (Nat.pow 95 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 41)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 42)) (Tropic.Pack.spot (Nat.pow 95 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 43)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 44)) (Tropic.Pack.spot (Nat.pow 95 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 43)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 95 37)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 45))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot (Nat.pow 95 9))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 95 42))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 17)) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 34)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 95 44)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 46))))))) (Tropic.Lin.plus _ _ _ _ _ q190 _ q285) 0 (@Tropic.checked _ q59 _ 95 rfl rfl) (Mist.Rule.bridge_s q31 q34 false q114 q292) :)
   have q295 := Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ _ qi2)) q294
   have q296 := @Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q52 q14)) (Tropic.Op.eqSub Mist.kit q52 q14) q295
   have q297 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord (x s) l) (minor j)
   have q303 := fun (q299 : Tropic.Good Mist.kit false false q49) => have q300 := (Tropic.Step.prod_sign Mist.kit q55 q49 q57 (@Eq.refl ℝ q57) false true (And.left q141) (Tropic.Step.of_zero Mist.kit q49 true q299) :);
     have q301 := (@Iff.mpr (Tropic.Good Mist.kit true true q52) (Tropic.Good Mist.kit true true q57) (Mist.Rule.eq_sign _ _ true q297) q300 :); (Mist.Rule.bridge_np q52 q14 false (Tropic.Step.of_zero _ _ false q296) q239 q301 :)
   have q305 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q59 47 q51 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 48 q50 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 24 q32 95 rfl rfl) (Tropic.Op.subRow Mist.kit q32 q50)
   have q306 := Tropic.Lin.rzPlus _ _ _ q81 _ (Tropic.Lin.rzNeg _ _ _ q305)
   have q307 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q79 _ q77) _ q306
   have q308 := Tropic.Lin.rzPlus _ _ _ q71 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q307)
   have q309 := Tropic.Lin.radd Mist.kit q59 q54 (Tropic.Pack.spot (Nat.pow 95 49)) (Tropic.spot_intro Mist.kit q59 49 q54 95 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.spot_intro Mist.kit q59 8 q15 95 rfl rfl) q53
     (Tropic.Pack.spot (Nat.pow 95 50)) (Tropic.spot_intro Mist.kit q59 50 q53 95 rfl rfl) (Tropic.Op.subRow Mist.kit q53 q15)
   have q310 := Tropic.Lin.rzNeg Mist.kit q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 49)) (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 50)))) q309
   have q311 := Tropic.Lin.rzPlus _ _ _ q89 _ (Tropic.Lin.rzPlus _ _ _ q91 _ q310)
   have q312 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q59 q56 _ (@Tropic.spot_intro _ q59 51 q56 95 rfl rfl) q50 _ (Tropic.spot_intro Mist.kit q59 48 q50 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 52 _ 95 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q59 _ (@Tropic.Lin.radd _ q59 q58 _ (@Tropic.spot_intro _ q59 53 q58 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 54 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 52 _ 95 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q313 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q59 q53 _ (Tropic.spot_intro Mist.kit q59 50 q53 95 rfl rfl) _ _ (@Tropic.spot_intro _ q59 54 _ 95 rfl rfl) (@Mist.Rule.eq_log q52 q57 q297))
   have q314 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q59 55 _ 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 9 q17 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q59 51 q56 95 rfl rfl) (Tropic.Op.subRow Mist.kit q56 q17)
   have q315 := Tropic.Lin.rzPlus _ _ _ q312 _ (Tropic.Lin.rzPlus _ _ _ q313 _ q314)
   have q316 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q88 _ q311) _ (Tropic.Lin.rzPlus _ _ _ q99 _ q315)
   have q317 := Tropic.Lin.ofZero _ _ true q51 _ (Tropic.Lin.rzPlus _ _ _ q308 _ q316)
   have q318 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) (Tropic.Lin.ofGood _ _ _ q51 _ _ _ q106 q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))) (@Tropic.Lin.ofGood _ q59 _ q51 _ _ _
     (@Tropic.spot_intro _ q59 12 _ 95 rfl rfl) q157)
   have q319 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro Mist.kit q59 17 q25 95 rfl rfl) (Tropic.Step.of_zero Mist.kit q25 false q171)
   have q320 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro Mist.kit q59 20 q29 95 rfl rfl) q179
   have q321 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro Mist.kit q59 23 q33 95 rfl rfl) q186
   have q322 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 20)) q320 (Tropic.Pack.spot (Nat.pow 95 23)) q321
   have q323 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 17)) q319 _ q322
   have q324 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q317 _ q318) _ q323
   have q325 := Tropic.Step.of_zero Mist.kit q54 false (Mist.Rule.bridge_eq _ _ q296)
   have q326 := Tropic.Lin.ofGood Mist.kit q59 true q51 false q54 (Tropic.Pack.spot (Nat.pow 95 49)) (Tropic.spot_intro Mist.kit q59 49 q54 95 rfl rfl) q325
   have q327 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (@Tropic.spot_intro _ q59 34 _ 95 rfl rfl) q231
   have q328 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 34))) q327 (Tropic.Pack.spot (Nat.pow 95 49)) q326
   have q329 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 30)) (@Tropic.Lin.ofGood _ q59 _ q51 _ _ _ (@Tropic.spot_intro _ q59 30 _ 95 rfl rfl) q208) _ q328
   have q330 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro Mist.kit q59 40 q45 95 rfl rfl) q254
   have q331 := Tropic.Lin.ofGood _ _ true q51 true _ _ q95 (Mist.Rule.bridge_lr q37 q18 false q147 q251)
   have q332 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) q331 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40))) q330
   have q339 := fun (q335 : Tropic.Good Mist.kit true true q55) => have q336 := (Tropic.Step.prod_sign _ _ q49 q57 rfl _ false q335 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q337 := (@Iff.mpr (Tropic.Good Mist.kit true true q52)
     (Tropic.Good Mist.kit true true q57) (Mist.Rule.eq_sign _ _ true q297) q336 :); (Mist.Rule.bridge_np q52 q14 false (Tropic.Step.of_zero _ _ false q296) q239 q337 :)
   have q340 := Tropic.Lin.ofGood _ _ true q51 true _ _ (@Tropic.spot_intro _ q59 55 _ 95 rfl rfl) (Mist.Rule.bridge_lr q55 q16 false q140 q339)
   let q344 : ℝ := Tropic.Op.sub Mist.kit q31 q49
   have q347 := fun (q343 : Tropic.Good Mist.kit true true q344) => have q345 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q344) (Tropic.Op.leSub Mist.kit q31 q49) q343 :);
     (@Iff.mp (q49 < q112) _ (Tropic.Op.ltNot Mist.kit q49 q31) (bad' j) q345 :)
   have q352 := fun (q348 : Tropic.Good Mist.kit true true q49) => have q349 := (Tropic.Step.prod_sign Mist.kit q55 q49 q57 (@Eq.refl ℝ q57) false true (And.left q141) q348 :); have q350 := (@Iff.mpr (Tropic.Good Mist.kit true true q52)
     (Tropic.Good Mist.kit true true q57) (Mist.Rule.eq_sign _ _ true q297) q349 :); (Mist.Rule.bridge_np q52 q14 false (Tropic.Step.of_zero _ _ false q296) q239 q350 :)
   have q354 := fun (q304 : ¬Tropic.Good Mist.kit false false q57) => have q333 := (Tropic.Step.of_zero Mist.kit q58 false (Mist.Rule.log_mul _ _ _ rfl q304) :); have q334 := (Tropic.Lin.ofGood Mist.kit q59 true q51 false q58
     (Tropic.Pack.spot (Nat.pow 95 53)) (Tropic.spot_intro Mist.kit q59 53 q58 95 rfl rfl) q333 :); have q341 := (Tropic.Lin.plus Mist.kit q59 true q51 (Tropic.Pack.spot (Nat.pow 95 53)) q334 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 55))) q340 :); have q342 := (Tropic.Lin.plus _ _ _ _ _ q329 _ (Tropic.Lin.plus _ _ _ _ _ q332 _ q341) :);
     (Tropic.Lin.finish Mist.kit q59 true q51 true (Tropic.Pack.spot (Nat.pow 95 47)) (Tropic.spot_intro Mist.kit q59 47 q51 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 2)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 95 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 95 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8)))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 9)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 95 12)) (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.Pack.spot
        (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 17)) (Tropic.Pack.spot (Nat.pow 95 18)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 18)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 21)) (Tropic.Pack.spot (Nat.pow 95 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 23)) (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 95 47)) (Tropic.Pack.spot (Nat.pow 95 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 24))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 95 27)) (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot
        (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 31))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 34)) (Tropic.Pack.spot (Nat.pow 95 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 7)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 95 35)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 49)) (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 50))))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 27))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 4)) (Tropic.Pack.spot (Nat.pow 95 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39)))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 40)) (Tropic.Pack.spot (Nat.pow 95 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 95 41)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 53)) (Tropic.Pack.spot (Nat.pow 95 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52)))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 50)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 54))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 55)) (Tropic.Pack.spot (Nat.pow 95 9))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 95 51))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 17))
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 95 34))) (Tropic.Pack.spot (Nat.pow 95 49)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 95 53)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 55))))))) (Tropic.Lin.plus _ _ _ _ _ q324 _ q342) 0 (@Tropic.checked _ q59 _ 95 rfl rfl) (Mist.Rule.bridge_s q31 q49 false q347 q352) :)
   have q356 := fun (q298 : ¬Tropic.Good Mist.kit false false q55) => Tropic.Step.prod_nz Mist.kit q55 q49 q57 rfl q298 q303 (Classical.byContradiction q354)
   have q357 := Tropic.Step.of_zero Mist.kit q55 true (Classical.byContradiction q356)
   have q358 := Tropic.Step.prod_sign _ _ q49 q57 rfl _ false q357 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q359 := @Iff.mpr (Tropic.Good Mist.kit true true q52) (Tropic.Good Mist.kit true true q57) (Mist.Rule.eq_sign _ _ true q297) q358
   have q360 := Mist.Rule.bridge_np q52 q14 false (Tropic.Step.of_zero _ _ false q296) q239 q359
   exact Classical.byContradiction (fun (q1 : ¬False) => q360))

/-- Norm of a linear combination via primitive representatives. -/
theorem value [DecidableEq σ] (w : World) (hf : Segre X x f)
    (u : σ → X.ι → ℂ) (hu : ∀ s, Represents X (x s) (u s)) (hn : ∀ s, w.sup (u s) = 1)
    (a : (σ → X.ι) → ℂ) :
    w.v (∑ i, a i * f i) = w.sup f * w.v (∑ i, a i * ∏ s, u s (i s)) := by
  obtain ⟨c, hc⟩ := hf
  choose b hb he using hu
  let d := c / ∏ s, b s
  have factor i : f i = d * ∏ s, u s (i s) := by
    simp only [hc, he, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    exact congrArg (· * _) (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr
      (fun s _ => hb s))).symm
  have ev i : w.v (f i) = w.v d * ∏ s, w.v (u s (i s)) := by
    rw [factor, map_mul, map_prod]
  have sup : w.sup f = w.v d := by
    refine le_antisymm (w.sup_le (w.v.nonneg d) ?_) ?_
    · intro i
      rw [ev]
      exact mul_le_of_le_one_right (w.v.nonneg _) (Finset.prod_le_one
        (fun _ _ => w.v.nonneg _) (fun s _ => (w.le_sup (u s) _).trans (hn s).le))
    · have peak (s : σ) : ∃ j, w.v (u s j) = 1 := by
        have : Nonempty X.ι := ⟨X.lead (x s)⟩
        simpa only [hn] using w.exists_eq_sup (u s)
      choose i hi using peak
      simpa only [ev, hi, Finset.prod_const_one, mul_one] using w.le_sup f i
  rw [sup, ← map_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [factor, mul_left_comm])

end Segre
end SAV.Trap
