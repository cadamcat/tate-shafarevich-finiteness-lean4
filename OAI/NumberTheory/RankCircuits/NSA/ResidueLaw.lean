-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Residue
public import OAI.NumberTheory.RankCircuits.NSA.Present

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Legality of residue field operations

Legal plots are families admitting legal lifts. Comparison, equality,
totalized residue, totalized inversion and of course the coefficient
field section are *not* assumed legal.
-/

namespace Scale

instance (G : Scale) : Law G.R (Space.witness (internalSpace Dyn.{0})) :=
  Law.present (fun x y => G.Mod x ∧ y = G.res x)

instance (G : Scale) : AllLegal G.R :=
  ⟨fun x => legal_present (legal_all x.val) ⟨x.mod,(res_val _).symm⟩⟩

variable {I : Obj} {G : Scale}

theorem legal_res_of_mod {f : I → ℝˢ} (hf : Legal f) (hm : ∀ i, G.Mod (f i)) :
    Legal (fun i => G.res (f i)) :=
  legal_family_present _ _ _ hf fun i => ⟨hm i,rfl⟩

end Scale

variable {G : Scale}

theorem Legal.liftRes {I : Obj} [Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : I ⟶ᵢ ℝˢ, (∀ i, G.Mod (g i)) ∧ f = fun i => G.res (g i) := by
  obtain ⟨g,hg,h⟩ := (legal_family_present_iff _ f).mp hf
  obtain ⟨g,rfl⟩ := hg.internal
  exact ⟨g,fun i => (h i).1,funext fun i => (h i).2⟩

theorem legal_of_approx {I : Obj} {f : I → G.R}
    (g : I → ℝˢ) (hg : Legal g) (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    Legal f :=
  legal_family_present _ _ _ hg fun i =>
    ⟨by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
         let q4 := Tropic.Step.one q3
         have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (g i - Scale.R.val (f i))) (@Iff.refl _) (h i)
         let q7 := Tropic.Step.two q3
         have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 2 (g i - Scale.R.val
           (f i)) 7 rfl rfl
         have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 3 (Scale.R.val (f i)) 7 rfl rfl
         have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 1 (g i) 7 rfl rfl
         have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q3 (g i) (Scale.R.val (f i)))
         have q12 := Tropic.Lin.ofZero _ _ false (g i) _ (Tropic.Lin.rzNeg _ _ _ q11)
         have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 0 q4 7 rfl rfl
         have q24 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g i) (Tropic.fork q3 2 (fun h => g i - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
         have q26 := fun (q1 : ¬Scale.Mod G (g i)) => have q16 := (fun (q13 : Tropic.Cmp q3 q7 (g i) (Scale.R.val (f i))) => have q14 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ _ _ _ _ q9 q4 _
           (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q3 q7 _ _ q13 (@Tropic.Step.cmp_z q3 _ _ q4 q1)) (@Tropic.Mag.rootMark q3 _)) _ (@Tropic.Mag.weak q3 _ _ q7 _ _ q10 _ _ q9 q13
           (@Tropic.Step.cmp_z q3 _ _ q4 q1) (@Tropic.Mag.twoMark q3 _)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q14
           (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q15 :) :); have q19 := (fun (q6 : ¬Tropic.Cmp q3 q7 (g i) (g i - Scale.R.val (f i))) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
           (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q16) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q6) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _
           (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q3 (Scale.v G) (g i) q4 q1) :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q3
           (Scale.v G) (g i) q4 q1) :); have q22 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q8 _ _ q21 q5 q20 :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q3 _ _ q7 _ _ q10 _ _ q8 (Classical.byContradiction q19)
           (Tropic.Step.cmp_z q3 (Scale.v G) (g i) q4 q1) (@Tropic.Mag.twoMark q3 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q10 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
         exact Classical.byContradiction q26), (Scale.res_eq (h i)).symm⟩

theorem Legal.approxRes {I : Obj} [Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : I ⟶ᵢ ℝˢ, ∀ i, g i =ₐ[G.v] (f i).val := by
  obtain ⟨g,h,rfl⟩ := hf.liftRes
  exact ⟨g,fun i => Scale.res_approx (h i)⟩

namespace Scale

def res' (G : Scale) (x : ℝˢ) (_h : G.Mod x) := G.res x

theorem legal_res' : Legal (res' G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.El (fixed ℝ)), Plot x → ∀ (x_1 : ∀ (i : Obj.El ↑I), Mod G (x i)), Plot x_1 → Plot fun i => res' G (x i) (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1
    (fun j => x (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I x hx h _h => (?_ : Plot fun i => res' G (x i) (h i))
  exact plot_iff_legal.mpr (legal_res_of_mod hx.asLegal h)

/-- Lift legality of a binary operation. -/
theorem legal_binary {f : G.R → G.R → G.R} (g : ℝˢ → ℝˢ → ℝˢ) (lg : Legal g)
    (h : ∀ x y, G.Mod x → G.Mod y →
      G.Mod (g x y) ∧ G.res (g x y) = f (G.res x) (G.res y)) : Legal f := by
  suffices p4h : ∀ (I : Probe) (x : Obj.El ↑I → R G), Plot x → ∀ (x_1 : Obj.El ↑I → R G), Plot x_1 → Plot fun i => f (x i) (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => p4h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I x hx y hy => (?_ : Plot fun i => f (x i) (y i))
  obtain ⟨x,m,rfl⟩ := hx.asLegal.liftRes
  obtain ⟨y,n,rfl⟩ := hy.asLegal.liftRes
  exact (plot_present _ _).mpr ⟨fun i => g (x i) (y i), by exact Plot.app (Plot.app (lg I) (Plot.app (legal_ieval_const x I) (plot_id I))) (Plot.app (legal_ieval_const y I) (plot_id I)),
    fun i => (h _ _ (m i) (n i)).imp id Eq.symm⟩

theorem legal_add : Legal (fun x y : G.R => x+y) :=
  legal_binary (fun x y => x+y) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
    fun _ _ h k => ⟨h.add k, res_add h k⟩

theorem legal_sub : Legal (fun x y : G.R => x-y) :=
  legal_binary (fun x y => x-y) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
    fun _ _ h k => ⟨h.sub k, res_sub h k⟩

theorem legal_mul : Legal (fun x y : G.R => x*y) :=
  legal_binary (fun x y => x*y) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
    fun _ _ h k => ⟨h.mul k, res_mul h k⟩

theorem legal_max : Legal (fun x y : G.R => max x y) :=
  legal_binary (fun x y => max x y) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
    fun _ _ h k => ⟨h.max k, res_max h k⟩

theorem legal_min : Legal (fun x y : G.R => min x y) :=
  legal_binary (fun x y => min x y) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
    fun _ _ h k => ⟨h.min k, res_min h k⟩

theorem legal_neg : Legal (fun x : G.R => -x) := by
  simp_rw [← zero_sub]
  exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_sub J) (legal_auto 0 J)) ‹Plot x›

theorem legal_abs : Legal (fun x : G.R => |x|) := by
  change Legal (fun x : G.R => max x (-x))
  exact fun I =>
          plot_fun fun J r x a =>
            Plot.app (Plot.app (legal_max J) ‹Plot x›) (Plot.app (legal_neg J) ‹Plot x›)

theorem legal_pow (n : ℕ) : Legal (fun x : G.R => x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun I => plot_fun fun J r x a => legal_auto 1 J
  | succ n ih =>
    have : Legal (fun x : G.R => x^n) := ih
    simp only [pow_succ]
    exact fun I =>
            plot_fun fun J r x a => Plot.app (Plot.app (legal_mul J) (Plot.app (this J) ‹Plot x›)) ‹Plot x›

-- constant denominator
theorem legal_div_const (y : G.R) : Legal (fun x : G.R => x/y) := by
  simp_rw [div_eq_mul_inv]
  exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_mul J) ‹Plot x›) (legal_auto y⁻¹ J)

def invNZ (x : G.R) (_h : x ≠ 0) : G.R := x⁻¹

set_option maxHeartbeats 4000000 in
theorem legal_invNZ : Legal (invNZ (G:=G)) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → R G), Plot x → ∀ (x_1 : ∀ (i : Obj.El ↑I), x i ≠ 0), Plot x_1 → Plot fun i => invNZ (x i) (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I x hx h _h => (?_ : Plot fun i => invNZ (x i) (h i))
  obtain ⟨x,m,rfl⟩ := hx.asLegal.liftRes
  refine (plot_present _ _).mpr ⟨fun i => (x i)⁻¹, by exact Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty I) (Plot.app
                                                        (legal_ieval_const x I) (plot_id I))), fun i => ?_⟩
  have hi : ¬ G.Tiny (x i) :=
    fun hi => h i (res_eq (by rw [R.val_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := ieval x i - 0
                                                have q6 := Tropic.Op.subRow q4 (ieval x i) (Tropic.Step.zero q4)
                                                have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval x i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                  Tropic.Step.zero q4) }) 2 q5 7 rfl rfl
                                                have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval x i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                  Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval x i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                  Tropic.Step.zero q4) }) 0 (ieval x i) 7 rfl rfl
                                                have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q6)
                                                have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) (ieval x i)) (Iff.refl (¬Grow (v G) 1 (ieval x i))) hi
                                                have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval x i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                  Tropic.Step.zero q4) }) 1 (Tropic.Step.one q4) 7 rfl rfl
                                                have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval x i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                  Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 2)))))) 7 rfl rfl
                                                have q24 := fun (q1 : ¬AlmostEq (v G) (ieval x i) 0) => have q14 := (fun (q13 : ¬Tropic.Cmp q4 (v G) (Tropic.Step.one q4) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :);
                                                  have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q18 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 (ieval x i)) =>
                                                  have q11 := (Tropic.Lin.plus q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => ieval x i) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                  Tropic.Step.zero q4) }) false q5 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q8 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                  (Tropic.Lin.ofSmall _ _ false _ true _ _ q9 q2) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q10) _ q11 :); (Tropic.Lin.finish _ _ _ _ true _
                                                  (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) _ q12 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q16 :);
                                                  have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q20 q5 _ q7 (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rootMark q4 _)) _
                                                  (@Tropic.Mag.weak q4 _ _ _ q5 _ q7 _ _ q9 (Classical.byContradiction q18) q16 (@Tropic.Mag.twoMark q4 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q20 q15 q19 _ q21 q22 :);
                                                  (Tropic.Mag.finish _ _ q23 :)
                                                exact Classical.byContradiction q24)))
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             let q2 := ieval x i
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) 0 q6 9 rfl rfl
             have q10 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.ofOne _ _ _ q9)
             have q12 := Tropic.Step.inv_good q5 q2 (q2⁻¹) rfl false false
             have q15 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) 2 q2 9 rfl rfl
             have q16 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) 1 (q2⁻¹) 9 rfl rfl
             have q21 := fun (q19 : ¬Tropic.Cmp q5 (v G) q6 q2) => @Iff.mp _ (¬¬Grow (v G) 1 q2) (Iff.refl (¬Tiny G q2)) hi (@Iff.mpr _ _ (@Iff.refl _) q19)
             have q22 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q15 (Classical.byContradiction q21) q8 (Tropic.Mag.rootMark q5 (v G))
             have q24 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2⁻¹) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot
               (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
             have q26 := fun (q1 : ¬Mod G q2⁻¹) => have q14 := (fun (q11 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z q5 (v G) (q2⁻¹) q6 q1 (Iff.mpr q12 q11) :); have q17 := (Tropic.Mag.ofInv _ _ _ _ q15 _ _ q16 (@Eq.refl (Obj.El
               (fixed ℝ)) (q2⁻¹)) q14 :); have q18 := (Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q17) :); have q23 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q10 2) _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) :);
               have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q16 q1 q8 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
             exact Classical.byContradiction q26), (res_inv (m i) hi).symm⟩

/-- Small for a scale: hyperfinite and moderate-cardinality. -/
class Small (G : Scale) (I : Obj.{u}) : Prop where
  finite : HFinite I
  mod : G.Mod (hcard I)


theorem small_hFinite (G : Scale) (I : Obj.{u}) [G.Small I] : HFinite I :=
  Small.finite G

theorem small_mod (G : Scale) (I : Obj.{u}) [G.Small I] : G.Mod (hcard I) :=
  Small.mod


theorem testable_of_bound {I : Obj} [fin : HFinite I]
    (h : (hcard I : ℝˢ) ≤ horizonH) : Testable I := by
  unfold horizonH at h
  exact ⟨fin,1,by (suffices q0 : ∀ {I : Type u_1} (capture : ℕ), LE.le (α := ℝ) (Nat.cast (Nat.card I)) (Nat.cast capture) → Nat.card I ≤ capture ^ OfNat.ofNat (nat_lit 1) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 i))
                        (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                        (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1) q9 :); have q23 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 horizonN q4) => have q11 := (Transfer.Prog.models_push _
                        (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q11 :);
                        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast horizonN) _ (fun i => Nat.cast (q4 i)) q10 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :);
                        have q22 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (Nat.card.{u_1} (q2 (q15.run i)))) (Nat.cast (q4 (q15.run i)))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
                        (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ I q2 q3 q15))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q4 (q15.run i)) q17 (Rep.reidx q5 q15) :);
                        have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2 ^ 1) _ _ q18 :); have q21 := (Transfer.finish (underN horizonN (hcard I) 1) _ q19 (fun (q20 : ShelfModel.Sample) => q0 _ (q16 q20)) :);
                        (Transfer.doneBase q15.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q25 :)
                      exact Transfer.doneClose _ _ q27); clear I fin h; intro I capture h); rw [pow_one]; exact_mod_cast h⟩

-- Low priority: also try scale-smallness to infer testability.
-- We intentionally try with an undetermined input (hence local exception to
-- synth-order heuristic): e.g., instance search can often fill in G
-- from a local instance. We add the bottom case for instances proving
-- smallness at all scales. In tricky cases use Small.testable explicitly.
set_option synthInstance.checkSynthOrder false in
instance (priority := 5) Small.testable (G : Scale) (I : Obj) [G.Small I] : Testable I :=
  have := G.small_hFinite I
  testable_of_bound (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         let q2 : (Hy ℝ) := hnatCast (hcard I)
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := Tropic.Step.one q5
                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                         let q10 := Tropic.Op.sub q5 q2 horizonH
                         let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => horizonH) (Tropic.fork q5 2 (fun h => q2) fun h => q10) }
                         have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 horizonH 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) (Tropic.Op.subRow q5 q2 horizonH)
                         have q13 := Tropic.Lin.ofZero _ _ true horizonH _ (Tropic.Lin.rzNeg _ _ _ q12)
                         have q23 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) horizonH
                         have q25 := fun (q22 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) q23 (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q22)
                         have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) horizonH q6) (Iff.refl (¬Grow (v G) horizonH 1)) (below G)
                         have q30 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                         have q32 := fun (q1 : ¬q2 ≤ horizonH) => have q17 := (fun (q15 : ¬Tropic.Good q5 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _) (@Tropic.Step.sign_cover q5 q10 q15)) :);
                           have q18 := (Tropic.Lin.ofGood _ _ _ horizonH _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) (Classical.byContradiction q17) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) horizonH q2) =>
                           have q14 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) q9 :); have q19 := (Tropic.Lin.plus q5 q11 true horizonH (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q14
                           (Tropic.Pack.spot (Nat.pow 7 3)) q18 :); (Tropic.Lin.finish q5 q11 true horizonH true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                           (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q19) 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ _) (@And.left _ _ horizon_inf)) :) :);
                           have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q25 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl)
                           (@small_mod _ _ qi1) q26 (Tropic.Mag.rootMark q5 (v G)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 horizonH 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl)
                           (Classical.byContradiction q21) q25 (Tropic.Mag.twoMark q5 (v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _
                           (Tropic.spot_intro q5 q11 1 horizonH 7 rfl rfl) q29 q8 _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q30 :); (Tropic.Mag.finish _ _ q31 :)
                         exact Classical.byContradiction q32))

instance (priority := 6) (I : Obj) [(⊥ : Scale).Small I] : Testable I :=
  Small.testable ⊥ I

def R.sqrt (x : G.R) : G.R := G.res (hsqrt x.val)

theorem res_sqrt_props {x : ℝˢ} (hx : G.Mod x) :
    0 ≤ G.res (hsqrt x) ∧ (G.res (hsqrt x))^2 = max (G.res x) 0 := by
  have h : G.Mod (hsqrt x) := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  let q4 := max x 0
                                  let q5 := Tropic.Step.zero q3
                                  let q6 := Tropic.Op.sub q3 q4 q5
                                  let q7 := hsqrt x ^ 2
                                  let q8 := Tropic.Step.one q3
                                  let q9 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q5) (Tropic.fork q3 2 (fun h => q4) fun h => Tropic.Op.sub q3 q7 q4))
                                                                    (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q7) fun h => Tropic.Op.sub q3 q4 x) (Tropic.fork q3 6 (fun h => x) (Tropic.fork q3 7 (fun h => q8) fun h => hsqrt x))) }
                                  have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q4 13 rfl rfl) (Tropic.Op.subRow q3 q4 q5)
                                  have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 q9 3 _ 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 4 q7 13 rfl rfl) (Tropic.Op.subRow q3 q7 q4)
                                  have q12 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                  have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q5)
                                  have q14 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q9 1 q5 13 rfl rfl) q13
                                  have q15 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q14
                                  let q17 := Tropic.Step.two q3
                                  have q18 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.radd q3 q9 _ _ (@Tropic.spot_intro q3 q9 5 _ 13 rfl rfl) x _ (@Tropic.spot_intro q3 q9 6 x 13 rfl rfl) q4 _
                                    (Tropic.spot_intro q3 q9 2 q4 13 rfl rfl) (@Tropic.Op.subRow q3 q4 x)) _ q11)
                                  have q22 := fun (q20 : Tropic.Good q3 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                  have q36 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q7 q4) (@And.right _ _ (@trop_hsqrt x)))
                                  have q37 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q3 q9 3 _ 13 rfl rfl) q36
                                  have q50 := fun (q1 : ¬Mod G (hsqrt x)) => have q25 := (fun (q23 : Tropic.Good q3 false false q7) => Tropic.Step.cmp_z q3 (v G) (hsqrt x) q8 q1 (@Iff.mp _ _
                                    (@Tropic.Step.pow_zero_link q3 _ q7 1 rfl) q23) :); have q28 := (Tropic.Mag.ofUnit _ _ (v G) _ (@Tropic.Mag.negUnit q3 q9 _ (@Tropic.Mag.ofPow q3 q9 _ _ (Tropic.spot_intro q3 q9 8
                                    (hsqrt x) 13 rfl rfl) q7 _ (Tropic.spot_intro q3 q9 4 q7 13 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q3 _ _ q8 q1))) :); have q33 := (fun (q19 : Tropic.Promo q3 true q7 x) =>
                                    have q26 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q25 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 6 x 13 rfl rfl) _ _
                                    (Tropic.spot_intro q3 q9 7 q8 13 rfl rfl) hx q26 (Tropic.Mag.rootMark q3 (v G)) :); have q29 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q3 q9 4 q7 13 rfl rfl) _ _
                                    (Tropic.spot_intro q3 q9 6 x 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q25 (Tropic.Mag.twoMark q3 (v G)) :); have q30 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) :);
                                    have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q3 q9 _ _ (@Tropic.Mag.ofUnit q3 q9 _ _ (@Tropic.Mag.ofOne q3 q9 _ (Tropic.spot_intro q3 q9 7 q8 13 rfl rfl))) _ (@Tropic.Mag.strong q3 q9 _ _ q8 _
                                    (Tropic.spot_intro q3 q9 7 q8 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 8 (hsqrt x) 13 rfl rfl) q1 q22)) _ q30 :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 7 q8 13 rfl rfl) _ _
                                    (Tropic.spot_intro q3 q9 8 (hsqrt x) 13 rfl rfl) q1 q22 _ q31 (@Tropic.checked q3 q9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q3 q9 6 x 13 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q34 :); have q42 := (fun
                                    (q40 : Tropic.Good q3 true true q7) => Tropic.Step.cmp_z q3 (v G) (hsqrt x) q8 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q7 1 rfl) (@Tropic.Step.sign_zero q3 q7
                                    (@Tropic.Step.pow_even q3 _ q7 1 rfl) q40)) :); have q44 := (fun (q16 : ¬Tropic.Cmp q3 q17 q7 (Tropic.Op.sub q3 q4 x)) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                    (@Tropic.spot_intro q3 q9 5 _ 13 rfl rfl) q16 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q37 :);
                                    (Tropic.Lin.finish q3 q9 true q7 true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q3 q9 4 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                    (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q3 q9 _ 13 rfl rfl) q42 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q44) q25 :); have q46 := (Tropic.Step.of_zero _ q6 true (Tropic.Op.maxComp q3 x q5 q45) :); have q47 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                    (Tropic.spot_intro q3 q9 0 q6 13 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q37 :);
                                    (Tropic.Lin.finish q3 q9 true q7 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                       (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q48) 0 (@Tropic.checked q3 q9 _ 13 rfl rfl) q42 :)
                                  exact Classical.byContradiction q50)
  constructor
  · rw [← G.res_zero, res_le_iff G.mod_zero h]; (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                 let q4 := 0 - hsqrt x
                                                 let q5 := max q4 0
                                                 let q6 := Tropic.Step.zero q3
                                                 let q7 := Tropic.Op.sub q3 q5 q6
                                                 let q8 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => hsqrt x) fun h => q6)) (Tropic.fork q3 3 (fun h =>
                                                   Tropic.Op.sub q3 q5 q4) (Tropic.fork q3 4 (fun h => q5) fun h => q7)) }
                                                 have q9 := Tropic.spot_intro q3 q8 3 (Tropic.Op.sub q3 q5 q4) 13 rfl rfl
                                                 have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q5 13 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                                                 have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 q5 13 rfl rfl)
                                                   (Tropic.Op.subRow q3 q5 q6)
                                                 have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                 have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 (hsqrt x) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q6 13 rfl rfl)
                                                   (Tropic.Op.subRow q3 q6 (hsqrt x))
                                                 have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q12
                                                 have q15 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q3 q8 1 (hsqrt x) 13 rfl rfl) (@And.left _ _ (@trop_hsqrt x))
                                                 let q19 := Tropic.Step.one q3
                                                 have q23 := fun (q21 : Tropic.Good q3 false false q19) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q21)
                                                 have q25 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q8 2 q6 13 rfl rfl) rfl
                                                 have q29 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 13 4)) 1))) 13 rfl rfl
                                                 have q42 := fun (q1 : ¬AlmostLE (v G) 0 (hsqrt x)) => have q20 := (fun (q18 : ¬Tropic.Cmp q3 (v G) q19 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q20) q23 :); have q31 := (fun (q17 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) => have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) q17 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 2)) q25 (Tropic.Pack.spot (Nat.pow 13 5)) q26 :);
                                                   have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q8 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q27 :); (Tropic.Lin.finish q3 q8 false q5 false (Tropic.Pack.spot (Nat.pow 13 4))
                                                   (Tropic.spot_intro q3 q8 4 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5)))) q28 0 q29 q24 :) :); have q33 := (fun
                                                   (q16 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q24 (Tropic.Op.maxComp q3 q4 q6 q16) :);
                                                   have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q15 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q34) :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q14) _ q35 :); have q40 := (fun
                                                   (q37 : Tropic.Good q3 true true q7) => have q38 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q6) q37 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q24 q38 :) :);
                                                   (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q36 0 (@Tropic.checked q3 q8 _ 13 rfl rfl) q40 :)
                                                 exact Classical.byContradiction q42)
  · rw [← res_pow h, (trop_hsqrt _).2, res_max hx G.mod_zero, res_zero]

theorem R.sqrt_props (x : G.R) : 0 ≤ x.sqrt ∧ x.sqrt^2 = max x 0 := by
  simpa [sqrt] using res_sqrt_props x.mod

@[simp] theorem R.val_sqrt (x : G.R) :
    x.sqrt.val = hsqrt x.val := by
  have t : 0 ≤ x.sqrt.val := x.sqrt_props.1
  apply (sq_eq_sq₀ t (trop_hsqrt _).1).mp
  rw [(trop_hsqrt _).2, ← R.val_pow, x.sqrt_props.2]
  rfl

theorem res_sqrt {x : ℝˢ} (hx : G.Mod x) :
    G.res (hsqrt x) = (G.res x).sqrt :=
  have h := res_sqrt_props hx
  have k := (G.res x).sqrt_props
  (sq_eq_sq₀ h.1 k.1).mp (h.2.trans k.2.symm)

theorem legal_sqrt : Legal (R.sqrt (G:=G)) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → R G), Plot x → Plot fun i => R.sqrt (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I x hx => (?_ : Plot fun i => R.sqrt (x i))
  obtain ⟨x,m,rfl⟩ := hx.asLegal.liftRes
  exact (plot_present _ _).mpr ⟨fun i => hsqrt (x i), by exact Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => √ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty I) (Plot.app
                                                           (legal_ieval_const x I) (plot_id I))),
    fun i => ⟨by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := ieval x i
                  let q3 := hsqrt q2
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  let q6 := max q2 0
                  let q7 := Tropic.Step.zero q5
                  let q8 := Tropic.Op.sub q5 q6 q7
                  let q9 := q3 ^ 2
                  let q10 := Tropic.Step.one q5
                  let q11 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q9 q6)) (Tropic.fork q5 5
                    (Tropic.fork q5 4 (fun h => q9) fun h => Tropic.Op.sub q5 q6 q2) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q10) fun h => q3))) }
                  have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
                  have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 3 _ 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) (Tropic.Op.subRow q5 q9 q6)
                  have q14 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                  have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q7)
                  have q16 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q11 1 q7 13 rfl rfl) q15
                  have q17 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q16
                  let q19 := Tropic.Step.two q5
                  have q20 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 5 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 q11 6 q2 13 rfl rfl) q6 _
                    (Tropic.spot_intro q5 q11 2 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 q2)) _ q13)
                  have q24 := fun (q22 : Tropic.Good q5 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
                  have q38 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q9 q6) (@And.right _ _ (@trop_hsqrt q2)))
                  have q39 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q11 3 _ 13 rfl rfl) q38
                  have q52 := fun (q1 : ¬Mod G q3) => have q27 := (fun (q25 : Tropic.Good q5 false false q9) => Tropic.Step.cmp_z q5 (v G) q3 q10 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q3 q9 1 rfl) q25) :);
                    have q30 := (Tropic.Mag.ofUnit _ _ (v G) _ (@Tropic.Mag.negUnit q5 q11 _ (@Tropic.Mag.ofPow q5 q11 q3 _ (Tropic.spot_intro q5 q11 8 q3 13 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) 2 rfl
                    (@Tropic.Step.cmp_z q5 _ q3 q10 q1))) :); have q35 := (fun (q21 : Tropic.Promo q5 true q9 q2) => have q28 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q27 :);
                    have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 6 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 7 q10 13 rfl rfl) (m i) q28 (Tropic.Mag.rootMark q5 (v G)) :); have q31 := (Tropic.Mag.weak _ _ _ q19 _ _
                    (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 q2 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q27 (Tropic.Mag.twoMark q5 (v G)) :); have q32 := (Tropic.Mag.plus _ _ _ _ q29 _
                    (Tropic.Mag.plus _ _ _ _ q30 _ q31) :); have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.ofUnit q5 q11 _ _ (@Tropic.Mag.ofOne q5 q11 _ (Tropic.spot_intro q5 q11 7 q10 13 rfl rfl))) _
                    (@Tropic.Mag.strong q5 q11 _ _ q10 _ (Tropic.spot_intro q5 q11 7 q10 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q11 8 q3 13 rfl rfl) q1 q24)) _ q32 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (Tropic.spot_intro q5 q11 7 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 q3 13 rfl rfl) q1 q24 _ q33 (@Tropic.checked q5 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
                    have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 6 q2 13 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q36 :); have q44 := (fun
                    (q42 : Tropic.Good q5 true true q9) => Tropic.Step.cmp_z q5 (v G) q3 q10 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q3 q9 1 rfl) (@Tropic.Step.sign_zero q5 q9 (@Tropic.Step.pow_even q5 q3 q9 1 rfl) q42)) :);
                    have q46 := (fun (q18 : ¬Tropic.Cmp q5 q19 q9 (Tropic.Op.sub q5 q6 q2)) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q11 5 _ 13 rfl rfl) q18 :); have q41 := (Tropic.Lin.plus _ _ _ _
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q39 :); (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 13 4))
                    (Tropic.spot_intro q5 q11 4 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0
                    (@Tropic.checked q5 q11 _ 13 rfl rfl) q44 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q27 :); have q48 := (Tropic.Step.of_zero _ q8 true (Tropic.Op.maxComp q5 q2 q7 q47) :);
                    have q49 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q11 0 q8 13 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q49 (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 3))) q39 :); (Tropic.Lin.finish q5 q11 true q9 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q50) 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q44 :)
                  exact Classical.byContradiction q52), (res_sqrt (m i)).symm⟩⟩

end Scale
end OAI.NumberTheory.RankCircuits.NSA
