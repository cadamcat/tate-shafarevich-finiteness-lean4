-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

/-- Parameters in a Fixed HX with summation scale G.

* q = 2^L sets “polynomial” here,
* S = 2^(L·g) suppression,
* M⁻¹ = movement tolerance,
* N = phase lanes.
-/
structure Clock (G : Scale) where
  L : ℕˢ
  g : ℕˢ
  g_inf : 1 ≺ (g : ℝˢ)
  g_le : g ≤ L
  N_mod : G.Mod ((2^(L*g^3) : ℕˢ) : ℝˢ)
  room : (2 : ℕˢ) ^ ((2^L : ℕˢ)^10) ≤ horizonN

variable {G : Scale}
namespace Clock
variable (c : Clock G)

def q : ℕˢ := 2^c.L
def S : ℕˢ := 2^(c.L*c.g)
def M : ℕˢ := 2^(c.L*c.g^2)
def N : ℕˢ := 2^(c.L*c.g^3)
def t : ℕˢ := c.L*c.g

/-- Summation room for binary gossip. -/
class Fast : Prop where
  gossip : G.Mod ((2^(c.t ^ 2) : ℕˢ) : ℝˢ)

end Clock

/-! ## Powers -/

theorem nat_bdd (n : ℕ) : (n:ℝˢ) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                 exact Classical.byContradiction q6)
  | succ n ih => rw [Nat.cast_succ]; (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 : (Obj.El (fixed ℝ)) := Nat.cast n + 1
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      let q11 := Tropic.Step.two q6
                                      have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) 2 (Nat.cast n) 7 rfl rfl
                                      have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) 0 q7 7 rfl rfl
                                      have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) 1 q3 7 rfl rfl
                                      have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Obj.El (fixed ℝ)) q3)
                                      have q16 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                      have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Nat.cast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q25 := fun (q1 : ¬Grow 2 q3 1) => have q19 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 (Nat.cast n)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0))
                                        (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q1) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q10) :); (Tropic.Lin.finish _ _ _ _ false _
                                        (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q17) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :);
                                        have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :); have q21 := (Tropic.Mag.weak _ _ _ q11 _ _ q12 _ _ q13 ih q20
                                        (Tropic.Mag.rootMark q6 q11) :); have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 _ _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q6 q11 q3 q7 q1)
                                        (Tropic.Mag.rootMark q6 q11)) :); have q24 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q13 _ _ q14 q1 q9 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                      exact Classical.byContradiction q25)

theorem pow_mod (x : ℝˢ) (n : ℕ) : x ^ n ≼ₐ[x] 1 :=
  by simpa using (show x ≼ₐ[x] 1 from by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                          have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                          have q8 := Tropic.Mag.ofUnit _ _ x _ (Tropic.Mag.ofOne _ _ _ q7)
                                          have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) 2
                                            (Tropic.Step.cost q4 x) 7 rfl rfl
                                          have q10 := Tropic.Mag.marked _ _ _ _ _ q9 (Tropic.Mag.rootMark q4 x)
                                          have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) 1 x 7 rfl rfl
                                          have q14 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => x) fun h => Tropic.Step.cost q4 x) }) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                          have q16 := fun (q1 : ¬Grow x x 1) => have q11 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (@Tropic.spot_intro q4 _ 1 x 7 rfl rfl) _ _ q9 (Tropic.Step.cost_lb q4 x) (Tropic.Step.cmp_z q4 x x
                                            (Tropic.Step.one q4) q1) (Tropic.Mag.twoMark q4 x) :); have q12 := (Tropic.Mag.plus _ _ _ _ q8 _ (Tropic.Mag.plus _ _ _ _ q10 _ q11) :);
                                            have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q13 q1 q6 _ q12 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                          exact Classical.byContradiction q16)).pow n

-- As in ScaleSeq.
private theorem much_of_pow {x y : ℝˢ} (hx : 2 ≤ x)
    (h : ∀ n : ℕ, x ^ n < y) : 1 ≺ₐ[x] y := by
  rintro ⟨n,hn⟩
  rw [abs_one, mul_one, abs_of_pos (show 0 < x by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Step.one q3
                                                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h =>
                                                     x) }) 0 2 11 rfl rfl
                                                   have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h =>
                                                     x) }) 1 q4 11 rfl rfl
                                                   have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                                   have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 x 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 x)
                                                   have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                   have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h =>
                                                     x) }) 3 x 11 rfl rfl
                                                   have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h => x) }) 2
                                                     (Tropic.Op.sub q3 2 x) 11 rfl rfl
                                                   have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 x)) (Tropic.Op.leSub q3 2 x) hx
                                                   have q19 := fun (q1 : ¬0 < x) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true x) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ x) q11) :);
                                                     have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :);
                                                     (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 x) fun h => x) }) true q4 true
                                                        (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)
                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                   exact Classical.byContradiction q19)), max_eq_right hx] at hn
  exact (h n).not_ge ((le_abs_self y).trans hn)

set_option maxHeartbeats 4000000 in
theorem two_fast (x : ℕˢ) (h : 1 ≺ (x:ℝˢ)) :
    1 ≺ₐ[(x:ℝˢ)] ((2^x:ℕˢ):ℝˢ) := by
  apply much_of_pow (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q3 : (Hy ℝ) := hnatCast x
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := Tropic.Step.one q5
                         let q7 := Tropic.Op.sub q5 2 q3
                         let q8 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2) fun h => q6) (Tropic.fork q5 2 (fun h => q7) fun h => q3) }
                         have q9 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q8 0 2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 q6 11 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                         have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q8 0 2 11 rfl rfl) (Tropic.Op.subRow q5 2 q3)
                         have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (Tropic.Lin.rzNeg _ _ _ q10)
                         have q12 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q8 1 q6 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h)
                         have q13 := Tropic.Lin.times q5 q8 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q12 2
                         have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 q6) (Iff.refl (¬Grow 2 q3 1)) h
                         have q23 := fun (q20 : Tropic.Good q5 true true q3) => have q21 := (Tropic.Step.sign_zero q5 q3 (trop_hnatCast x) q20 :); (Tropic.Step.cmp_z _ _ _ _ q22 q21 :)
                         have q24 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                           (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 11 3))) 1))) 11 rfl rfl
                         have q26 := fun (q1 : ¬2 ≤ q3) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) (@Tropic.Step.sign_cover q5 q7 q14)) :);
                           have q17 := (Tropic.Lin.ofGood q5 q8 true q3 false q7 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q8 2 q7 11 rfl rfl) (Classical.byContradiction q16) :); have q18 := (Tropic.Lin.plus _ _ _ _ _ q13
                           (Tropic.Pack.spot (Nat.pow 11 2)) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q11) _ q18 :);
                           (Tropic.Lin.finish q5 q8 true q3 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q8 3 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                              (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot
                              (Nat.pow 11 2)))) q19 0 q24 q23 :)
                         exact Classical.byContradiction q26)); intro n
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds zero_lt_one))
  have hh : (N:ℝˢ) ≤ x := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (Hy ℝ) := hnatCast x
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Tropic.Step.one q5
                              have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                              let q10 := Tropic.Op.sub q5 (Nat.cast N) q2
                              let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Nat.cast N) fun h => q10) }
                              have q12 := Tropic.spot_intro q5 q11 2 (Nat.cast N) 7 rfl rfl
                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Tropic.Op.subRow q5 (Nat.cast N) q2)
                              have q14 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                              have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q23 := Tropic.Step.two q5
                              have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q2 q6) (Iff.refl (¬Grow 2 q2 1)) h
                              have q25 := fun (q20 : Tropic.Good q5 true true q2) => have q21 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast x) q20 :); (Tropic.Step.cmp_z _ _ _ _ q24 q21 :)
                              have q32 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                              have q34 := fun (q1 : ¬Nat.cast N ≤ q2) => have q17 := (fun (q15 : ¬Tropic.Good q5 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 q10 q15)) :);
                                have q18 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) (Classical.byContradiction q17) :); have q27 := (fun (q9 : ¬Tropic.Promo q5 true q2 (Nat.cast N)) =>
                                have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q9) (Tropic.Pack.spot (Nat.pow 7 3)) q18 :);
                                (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3))))
                                (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :);
                                have q29 := (Tropic.Step.cmp_link _ q23 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q30 := (Tropic.Mag.weak _ _ _ q23 _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (nat_bdd N) q29
                                (Tropic.Mag.rootMark q5 q23) :); have q31 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 q28 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q5 q23) :);
                                have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q24 q8 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :);
                                (Tropic.Mag.finish _ _ q33 :)
                              exact Classical.byContradiction q34)
  (suffices q0 : ∀ (x : ℕ), LE.le (α := ℝ) (Nat.cast N) (Nat.cast x) → HPow.hPow (α := ℝ) (Nat.cast x) n < Nat.cast (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) x) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n (hnatCast x)
      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q27 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast N) _ (fun i => Nat.cast N) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast N)) :);
        have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q7 :); have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast N) (Nat.cast (q2 (q9.run i)))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ (fun i => q2
        (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x ^ n) _ (fun i => Nat.cast (q2
        (q9.run i)) ^ n) (@Transfer.Prog.models_empty q9.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 x) _
        (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q3 q9)) :); have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (2 ^ x) _ (fun i => Nat.cast 2 ^ q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (2 ^ x)) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (2 ^ x)) _ (fun i => Nat.cast (Nat.cast 2 ^ q2 (q9.run i))) q15 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :);
        have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 _ (q10 q22)) :); (Transfer.doneBase q9.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ hh _ q8 q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
      exact Transfer.doneClose _ _ q27); clear x h hh; intro x hh)
  simpa using (div_lt_one (by positivity)).mp (hN x (by exact_mod_cast hh))

theorem two_gap (x y : ℕˢ) (hx : 1 ≤ (x:ℝˢ)) (h : (x:ℝˢ) ≺ y) :
    1 ≺ₐ[((2^x:ℕˢ):ℝˢ)] ((2^y:ℕˢ):ℝˢ) := by
  apply much_of_pow
  · (suffices q0 : ∀ (x5 : ℕ), (@LE.le ℝ _ 1 (Nat.cast x5)) → @LE.le ℝ _ (Nat.cast (nat_lit 2)) (Nat.cast (Nat.cast (nat_lit 2) ^ x5)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q21 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (q2 (q9.run i)))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ (Nat.cast 2)) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ x q2 q3 q9)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ x) _
          (fun i => Nat.cast 2 ^ q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (2 ^ x)) _ q14 :); have q16 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (2 ^ x)) _ (fun i => Nat.cast (Nat.cast 2 ^ q2 (q9.run i))) q12 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun
          (q18 : ShelfModel.Sample) => q0 _ (q10 q18)) :); (Transfer.doneBase q9.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ hx _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
        exact Transfer.doneClose _ _ q23); clear x hx h; intro x hx)
    have : x ≠ 0 := by rintro rfl; norm_num at hx
    exact_mod_cast le_self_pow₀ (by decide : 1 ≤ (2:ℕ)) this
  intro n
  have hh : (x:ℝˢ) * n < y := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast x
                                  let q3 := q2 * Nat.cast n
                                  let q4 : (Hy ℝ) := hnatCast y
                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                  let q8 := Tropic.Step.two q7
                                  let q9 := Tropic.Step.one q7
                                  let q10 := Tropic.Op.sub q7 q9 q2
                                  let q11 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q2) (Tropic.fork q7 1 (fun h => q4) fun h => q9)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Nat.cast n)
                                    fun h => q3) (Tropic.fork q7 5 (fun h => q10) fun h => Tropic.Op.sub q7 q4 q3)) }
                                  have q13 := @Iff.mp (1 ≤ q2) (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q9 q2) hx
                                  have q14 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q11 5 q10 11 rfl rfl) q13
                                  have q18 := fun (q5 : ¬Tropic.Cmp q7 q8 q9 q2) => have q12 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q11 0 q2 11 rfl rfl) q5 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 11 0))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q9 _ (@Tropic.Lin.radd q7 _ _ _
                                    (@Tropic.spot_intro q7 _ 5 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q7 _ 0 q2 11 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 2 q9 11 rfl rfl) (@Tropic.Op.subRow q7 q9 q2))) _ q15 :);
                                    (Tropic.Lin.finish q7 q11 true q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q7 _ 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                       (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 11 5))))) q16 0 (@Tropic.checked q7 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q7) :)
                                  have q21 := fun (q19 : Tropic.Good q7 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
                                  have q22 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21
                                  have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q11 2 q9 11 rfl rfl)
                                  have q24 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q23)
                                  have q25 := Tropic.spot_intro q7 q11 3 (Nat.cast n) 11 rfl rfl
                                  have q37 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q4 q2) (@Iff.refl _) h
                                  have q38 := fun (q35 : Tropic.Good q7 true true q4) => have q36 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast y) q35 :); (Tropic.Step.cmp_z _ _ _ _ q37 q36 :)
                                  have q52 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                  have q54 := fun (q1 : ¬q3 < q4) => have q30 := (fun (q28 : ¬Tropic.Op.le q7 q4 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 q3 q4) q28) :); have q31 := (@Iff.mp _ (Tropic.Good q7 true true
                                    (Tropic.Op.sub q7 q4 q3)) (Tropic.Op.leSub q7 q4 q3) (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q7 q11 6 _ 11 rfl rfl) q31 :); have q40 := (fun
                                    (q26 : ¬Tropic.Promo q7 true q4 q3) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q11 4 q3 11 rfl rfl) q26 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 11 4))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q11 _ q4 _ (@Tropic.Lin.radd q7 q11 _ _
                                    (@Tropic.spot_intro q7 q11 6 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q7 q11 4 q3 11 rfl rfl) q4 _ (Tropic.spot_intro q7 q11 1 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 q3))) _ q33 :);
                                    (Tropic.Lin.finish q7 q11 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q11 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                    (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 11 6))))) q34 0 (@Tropic.checked q7 q11 _ 11 rfl rfl) q38 :) :); have q41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40) :); have q42 := (Tropic.Step.cmp_link _ q8 _ _ q41
                                    (Tropic.Step.cmp_z _ _ _ _ q37) :); have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q11 0 q2 11 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q7 q11 4 q3 11 rfl rfl) rfl q42 :);
                                    have q44 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.ofUnit _ _ q8 _ q43) :); have q48 := (fun (q45 : Tropic.Good q7 false false (Nat.cast n)) => have q46 := (Tropic.Step.prod_right q7 q2
                                    (Nat.cast n) q3 rfl q45 :); (Tropic.Step.cmp_link _ q8 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q37) q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ q8 _ _ q25 _ _ (Tropic.spot_intro q7 q11 2 q9 11 rfl rfl)
                                    (nat_bdd n) q48 (Tropic.Mag.rootMark q7 q8) :); have q50 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q11 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 q3 11 rfl rfl) q41
                                    (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q7 q8) :); have q51 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q7 q11 0 q2 11 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q4 11 rfl rfl) q37 q22 _ q51 q52 :); (Tropic.Mag.finish _ _ q53 :)
                                  exact Classical.byContradiction q54)
  (suffices q0 : ∀ (x y : ℕ), HMul.hMul (α := ℝ) (Nat.cast x) (Nat.cast n) < Nat.cast y → HPow.hPow (α := ℝ) (Nat.cast (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) x)) n < Nat.cast (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) y) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast x) (Nat.cast n)
      have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q19 : (Hy ℝ) := hnatCast (2 ^ x)
      have q20 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n q19
      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast n) _ (fun i => Nat.cast n) q9 (@Transfer.tr_std q1 ℝ (Nat.cast n)) :); have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x * Nat.cast n) _ (fun i => Nat.cast (q2 i) * Nat.cast n) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10) :); have q35 := (fun (q4 : ShelfModel.Sample → ℕ)
        (q5 : Rep q1 y q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast y) _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast y) _ (fun i => Nat.cast (q4 i)) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q34 := (fun (q16 : Reidx q1)
        (q17 : ∀ (i : ShelfModel.Sample), HMul.hMul (α := ℝ) (Nat.cast (q2 (q16.run i))) (Nat.cast n) < Nat.cast (q4 (q16.run i))) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 x) _
        (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ x q2 q3 q16)) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ x) _ (fun i => Nat.cast 2 ^ q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (2 ^ x)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i => Nat.cast (Nat.cast 2 ^ q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q19 ^ n) _ (fun i => Nat.cast (Nat.cast 2 ^ q2 (q16.run i)) ^ n) (@Transfer.Prog.models_empty q16.stage) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q24) :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage)
        (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ y q4 q5 q16)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ y) _ (fun i => Nat.cast 2 ^ q4 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) q26 :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (2 ^ y)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (2 ^ y)) _ (fun i => Nat.cast (Nat.cast 2 ^ q4
        (q16.run i))) q25 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ (q17 q31) :); (Transfer.doneBase q16.stage _
        (Transfer.finish _ _ q30 q32) :) :); (Transfer.dischargeProof _ _ _ hh _ q15 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :)
      exact Transfer.doneClose _ _ q39); clear x y hx h hh; intro x y hh)
  push_cast
  rw [←pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by exact_mod_cast hh)

theorem two_mod (x y : ℕˢ) (h : (x:ℝˢ) ≼ y) :
    ((2^x:ℕˢ):ℝˢ) ≼ₐ[((2^y:ℕˢ):ℝˢ)] 1 := by
  obtain ⟨n,hn⟩ := h
  refine ⟨2^n, ?_⟩
  (suffices q0 : ∀ (x5 : ℕ), ∀ (x6 : ℕ), (@LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast x5)) (@HMul.hMul ℝ ℝ ℝ
     (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ (@NPow.toPow ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow)) (@max ℝ
     (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup) (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _
     (Nat.cast (nat_lit 2)))) n) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast x6)))) → @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (Nat.cast
     (nat_lit 2) ^ x5))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (@HPow.hPow ℝ ℕ ℝ (@instHPow ℝ ℕ (@NPow.toPow ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow)) (@max ℝ
     (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup) (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _
     (Nat.cast (Nat.cast (nat_lit 2) ^ x6)))) (2 ^ n)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (hnatCast x)
      let q10 := fixed ℝ
      have q15 := fun (q7 : ShelfModel.Stage) => have q13 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 (I := q10) (α := fun (i : ShelfModel.Sample) => ℝ) (hnatCast x) q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
        (hnatCast x) _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q10 _ q11 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q13 :)
      have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q22 : (Hy ℝ) := max 2 |2|
      let q23 := q22 ^ n
      let q24 : (Hy ℝ) := hnatCast y
      have q25 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q23 (|q24|)
      have q26 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow n q22
      have q27 := @instMaxHy._proof_1 ℝ SemilatticeSup.toMax 2 (|2|)
      have q29 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 2
      have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : @Rep q30 q10 (fun i => ℝ) 2 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 2 _ q31
        (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q10 _ q33 (@Transfer.tr_std q30 Type ℝ) :); (Transfer.doneBase q30 _ q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℝ) q35 :)
      have q43 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q24
      have q51 := fun (q44 : ShelfModel.Stage) => have q49 := (fun (q45 : ShelfModel.Sample → ℝ) (q46 : Rep q44 (α := fun (i : ShelfModel.Sample) => ℝ) q24 q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q24 _ q45
        (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q10 _ q47 (@Transfer.tr_std q44 Type ℝ) :); (Transfer.doneBase q44 _ q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type ℝ) q49 :)
      let q61 : (Hy ℝ) := hnatCast (2 ^ x)
      have q62 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q61
      have q70 := fun (q63 : ShelfModel.Stage) => have q68 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q63 q61 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q61 _ q64 (@Transfer.Prog.models_empty q63) q65 :);
        have q67 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q10 _ q66 (@Transfer.tr_std q63 Type ℝ) :); (Transfer.doneBase q63 _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℝ) q68 :)
      let q77 : (Hy ℝ) := hnatCast (2 ^ y)
      let q78 := |q77|
      let q79 := max 2 q78
      let q80 := q79 ^ 2 ^ n
      have q81 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q80 (|1|)
      have q82 := @instNPowHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toNPow (2 ^ n) q79
      have q84 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q77
      have q92 := fun (q85 : ShelfModel.Stage) => have q90 := (fun (q86 : ShelfModel.Sample → ℝ) (q87 : Rep q85 q77 q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q77 _ q86 (@Transfer.Prog.models_empty q85) q87 :);
        have q89 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q10 _ q88 (@Transfer.tr_std q85 Type ℝ) :); (Transfer.doneBase q85 _ q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 Type ℝ) q90 :)
      have q102 := @internal_abs ℝ Real.linearOrder Real.instAddGroup 1
      have q110 := fun (q103 : ShelfModel.Stage) => have q108 := (fun (q104 : ShelfModel.Sample → ℝ) (q105 : @Rep q103 q10 (fun i => ℝ) 1 q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 1 _ q104
        (@Transfer.Prog.models_empty q103) q105 :); have q107 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q10 _ q106 (@Transfer.tr_std q103 Type ℝ) :); (Transfer.doneBase q103 _ q107 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 Type ℝ) q108 :)
      have q124 := fun (q1 : ShelfModel.Stage) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (|2|) _ (fun i => |Nat.cast 2|) q28 (Transfer.rep_rewrite _ _ _ q29 _ _ q39) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ q22 _ (fun i => max (Nat.cast 2) |Nat.cast 2|) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q40) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q23 _ (fun i => max
        (Nat.cast 2) |Nat.cast 2| ^ n) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q41) :); have q122 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
        (hnatCast x) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
        (|hnatCast x|) _ (fun i => |Nat.cast (q2 i)|) (@Transfer.Prog.models_empty q1) (Transfer.rep_rewrite _ _ _ q6 _ _ q19) :); have q120 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q52 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast y) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ q24 _ (fun i => Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
        (|q24|) _ (fun i => |Nat.cast (q4 i)|) q42 (Transfer.rep_rewrite _ _ _ q43 _ _ q55) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q23 * |q24|) _ (fun i => max (Nat.cast 2) |Nat.cast 2| ^ n * |Nat.cast (q4 i)|) q20
        (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q56) :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :); have q119 := (fun (q59 : Reidx q1) (q60 : ∀ (i : ShelfModel.Sample), |Nat.cast (q2
        (q59.run i))| ≤ HPow.hPow (α := ℝ) (max (Nat.cast (nat_lit 2)) |Nat.cast (nat_lit 2)|) n * |Nat.cast (q4 (q59.run i))|) => have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 x) _
        (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ x q2 q3 q59)) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ x) _ (fun i => Nat.cast 2 ^ q2 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (2 ^ x)) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q61 _ (fun i => Nat.cast (Nat.cast 2 ^ q2 (q59.run i))) (@Transfer.Prog.models_empty q59.stage) q73 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (|q61|) _ (fun i => |Nat.cast (Nat.cast 2 ^ q2 (q59.run i))|)
        (@Transfer.Prog.models_empty q59.stage) (Transfer.rep_rewrite _ _ _ q62 _ _ q75) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q59.stage)
        (@Transfer.tr_std q59.stage ℝ (Nat.cast 2)) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ y q4 q5 q59)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ y) _ (fun i => Nat.cast 2 ^ q4
        (q59.run i)) (@Transfer.Prog.models_empty q59.stage) q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (2 ^ y)) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q77 _
        (fun i => Nat.cast (Nat.cast 2 ^ q4 (q59.run i))) (@Transfer.Prog.models_empty q59.stage) q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q96 :); have q98 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q10 _ q78 _ (fun i => |Nat.cast (Nat.cast 2 ^ q4 (q59.run i))|) q83 (Transfer.rep_rewrite _ _ _ q84 _ _ q97) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ SemilatticeSup.toMax 2 q78) _ q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q79 _ (fun i => max (Nat.cast 2) |Nat.cast (Nat.cast 2 ^ q4 (q59.run i))|) (@Transfer.Prog.models_empty q59.stage) q99 :); have q101 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q10 _ q80 _ (fun i => max (Nat.cast 2) |Nat.cast (Nat.cast 2 ^ q4 (q59.run i))| ^ 2 ^ n) (@Transfer.Prog.models_empty q59.stage) (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q100) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std q59.stage ℝ 1) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q110) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (|1|) _ (fun i => |1|) q101 (Transfer.rep_rewrite _ _ _ q102 _ _ q112) :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ (q80 * |1|) _ (fun i => max (Nat.cast 2) |Nat.cast (Nat.cast 2 ^ q4 (q59.run i))| ^ 2 ^ n * |1|) q76 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q113) :); have q115 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q114 :); have q117 := (fun (q116 : ShelfModel.Sample) => q0 _ _ (q60 q116) :); (Transfer.doneBase q59.stage _ (Transfer.finish _ _ q115 q117) :) :); (Transfer.dischargeProof _ _ _ hn _ q58 q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q122 :)
      exact Transfer.doneClose _ _ q124); clear x y hn; intro x y hn)
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hn
  norm_num at hn
  rw [abs_one,mul_one]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  push_cast
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_comm]
  exact_mod_cast hn

/-! ## Clock triggers -/
variable (c : Clock G)

theorem Clock.g_trigger : 1 ≺ (c.g:ℝˢ) ∧ (c.g:ℝˢ) ≤ c.L := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   have q4 := Tropic.Op.leSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }) (hnatCast c.g) (hnatCast c.L)
   have q5 := Tropic.X.Map.weak ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }) (Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal c.g c.L
   have q6 := @Iff.mp _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast c.g)
     (hnatCast c.L))) q5 (@g_le G c)
   have q7 := @Iff.mpr _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast c.g)
     (hnatCast c.L))) q4 q6
   have q8 := fun (q1 : @Not (@And (@Much (Hy ℝ) _ _ 2 1 (hnatCast c.g)) (@LE.le (Hy ℝ) _ (hnatCast c.g) (hnatCast c.L)))) => q1 (And.intro (@g_inf G c) q7)
   exact Classical.byContradiction q8)

theorem Clock.L_trigger :
    1 ≺ (c.L:ℝˢ) ∧ 1 ≺ₐ[(c.L:ℝˢ)] (c.q:ℝˢ) := by
  have h : 1 ≺ (c.L:ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 : (Hy ℝ) := hnatCast c.L
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 := Tropic.Step.one q6
                               have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                               let q11 := Tropic.Step.two q6
                               let q14 : (Hy ℝ) := hnatCast c.g
                               let q15 := Tropic.Op.sub q6 q14 q3
                               let q16 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => q3) fun h => q15) }
                               have q17 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q14 q3) (@And.right _ _ (@g_trigger G c))
                               have q18 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q16 3 q15 7 rfl rfl) q17
                               have q24 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q7) (@Iff.refl _) (@And.left _ _ (@g_trigger G c))
                               have q25 := fun (q22 : Tropic.Good q6 true true q14) => have q23 := (Tropic.Step.sign_zero q6 q14 (trop_hnatCast c.g) q22 :); (Tropic.Step.cmp_z _ _ _ _ q24 q23 :)
                               have q27 := fun (q13 : ¬Tropic.Cmp q6 q11 q14 q3) => have q19 := (Tropic.Lin.ofSmall q6 q16 true q14 true q3 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) q13 :);
                                 have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q18 :); have q21 := (Tropic.Lin.plus _ _ _ _ _
                                 (@Tropic.Lin.ofZero q6 _ _ q14 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 2 q3 7 rfl rfl) q14 _ (@Tropic.spot_intro q6 _ 1 q14 7 rfl rfl)
                                 (@Tropic.Op.subRow q6 q14 q3))) _ q20 :); (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q14 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q21 0 (@Tropic.checked q6 q16 _ 7 rfl rfl) q25 :)
                               have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q24)
                               have q30 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q24)
                                 (Tropic.Mag.rootMark q6 q11)
                               have q31 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                               have q33 := fun (q1 : ¬Much 2 1 q3) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q16 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 7 rfl rfl) (Classical.byContradiction q12) q28 (Tropic.Mag.rootMark q6 q11) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q16 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q14 7 rfl rfl) q24 q9 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
                               exact Classical.byContradiction q33)
  exact ⟨h,two_fast _ h⟩

theorem Clock.N_trigger :
    G.Mod c.N ∧ 1 ≺ₐ[(c.M:ℝˢ)] (c.N:ℝˢ) := by
  constructor
  · exact c.N_mod
  · apply two_gap <;> (first
                       | (set_option backward.isDefEq.respectTransparency false in
                          let q2 := c.g ^ 2
                          let q3 : (Hy ℝ) := hnatCast (c.L * q2)
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          let q6 := Tropic.Step.one q5
                          let q8 := Tropic.Op.sub q5 q6 q3
                          let q9 := Tropic.Step.two q5
                          let q10 : (Hy ℝ) := hnatCast c.L
                          have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (@And.left _ _ (@L_trigger G c))
                          let q13 : (Hy ℝ) := hnatCast c.g
                          let q14 := q13 ^ 2
                          let q15 : (Hy ℝ) := hnatCast q2
                          have q16 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q13 q6) (@Iff.refl _) (@And.left _ _ (@g_trigger G c))
                          have q17 := Tropic.Op.aliasEq q5 q15 q14 (Cash.NSARules.nat_pow c.g 2)
                          have q18 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q19 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q13 _ _ _ 1 1 q18
                          have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                          have q21 := Tropic.X.NF.mul _ q13 q13 q14 _ _ _ (Tropic.Op.powTwo q5 q13) (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.atom q5 q13) q20
                          let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q23 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q22
                          have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                          let q25 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q22
                          have q26 := Tropic.X.NF.scale q5 q14 q15 q25 q25 0 1 0 0 rfl q17 q21 q24
                          have q29 := fun (q12 : ¬Tropic.Cmp q5 q9 q14 q15) => have q27 := (Tropic.X.D.small q5 false q14 false q15 q25 q26 q12 :);
                            (Tropic.Step.prod_nz q5 q13 q13 q14 (Tropic.Op.powTwo q5 q13) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.X.D.donePos _ _ _ _ q27 q21) :)
                          have q30 := Tropic.Step.prod_nz q5 q13 q13 q14 (Tropic.Op.powTwo q5 q13) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Step.cmp_z _ _ _ _ q16)
                          have q31 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30
                          let q32 := q10 * q15
                          have q33 := Tropic.Op.aliasEq q5 q3 q32 (Cash.NSARules.nat_mul c.L q2)
                          have q34 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q10 _ _ _ 1 q23
                          have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                          let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) q22
                          let q37 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q36
                          have q38 := Tropic.X.NF.mul q5 q10 q15 q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q5)))) q25 q37 (@Eq.refl (Hy ℝ) q32) (Tropic.X.NF.atom q5 q10) q26 q35
                          have q39 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q36
                          have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 (@Eq.refl Bool true)
                          have q41 := Tropic.X.NF.scale q5 q32 q3 q37 q37 0 1 0 0 (@Eq.refl Bool true) q33 q38 q40
                          have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                          have q44 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q43
                          let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q36
                          have q46 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q43 q45 q37 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q43 q42 q44
                          have q47 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q3) (Tropic.X.NF.one q5) q41 q46
                          have q48 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q45 q43
                          have q49 := Tropic.X.NF.sub q5 q8 q6 (Tropic.Op.sub q5 q8 q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q43 q45) q43 q45 (Tropic.Op.subRow q5 q8 q6) q47 (Tropic.X.NF.one q5) q48
                          have q50 := Tropic.X.G.mul _ _ _ _ _ (XRTrop.hnat c.g) (XRTrop.hnat c.g) (Tropic.Op.powTwo q5 q13)
                          have q51 := Tropic.X.G.mul _ _ _ _ _ (XRTrop.hnat c.L) (Tropic.X.G.multiple _ _ _ _ _ q50 q17) rfl
                          have q52 := Tropic.X.G.sub _ _ q6 _ _ (Tropic.X.G.one q5 XRTrop.discrete) (Tropic.X.G.multiple _ _ _ _ _ q51 q33) (Tropic.Op.subRow q5 q6 q3)
                          have q55 := Tropic.Step.prod_sign q5 q10 q15 q32 rfl false false (Cash.NSARules.nat_nonneg c.L) (trop_hnatCast q2)
                          have q57 := fun (q7 : ¬Tropic.Good q5 true true q8) => have q53 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q52 rfl) q7 :); have q54 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.good _ true q32 false _ _ q49 q53) q38 q42 :); (Tropic.Step.prod_nz q5 q10 q15 q32 rfl (Tropic.Step.cmp_z _ _ _ _ q11) q31 (Tropic.Step.sign_zero _ _ q55 q54) :)
                          have q58 := @Iff.mpr (1 ≤ q3) (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 q6 q3) (Classical.byContradiction q57)
                          exact Classical.byContradiction (fun (q1 : ¬1 ≤ q3) => q1 q58))
                       | (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 := c.g ^ 2
                          let q4 : (Hy ℝ) := hnatCast (c.L * q3)
                          let q5 : (Hy ℝ) := hnatCast (c.L * c.g ^ 3)
                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                          let q9 := Tropic.Step.one q8
                          have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                          let q12 : (Hy ℝ) := hnatCast c.g
                          let q14 := Tropic.Op.pow q8 q12 1
                          have q15 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q8 q12)
                          let q16 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                          have q17 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q16
                          have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                          have q19 := Tropic.X.NF.scale q8 q12 q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q16) 0 1 0 0 rfl q15
                            (Tropic.X.NF.atom q8 q12) q18
                          have q21 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q25 := Tropic.Step.two q8
                          have q26 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q12 q9) (@Iff.refl _) (@And.left _ _ (@g_trigger G c))
                          have q27 := fun (q13 : Tropic.Good q8 false false q14) => have q20 := (Tropic.X.D.good _ _ q12 _ _ _ q19 (Tropic.Step.of_zero _ _ true q13) :); have q23 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.negate _ _ _ _ _ q20 q21) (Tropic.X.NF.atom q8 q12) q22 :); have q24 := (Tropic.Step.sign_zero q8 q12 (Cash.NSARules.nat_nonneg c.g) q23 :); (Tropic.Step.cmp_z _ _ _ _ q26 q24 :)
                          let q28 := Tropic.Op.pow q8 q12 2
                          have q29 := Tropic.Step.prod_nz q8 q12 q12 q28 (Tropic.Op.powTwo q8 q12) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.cmp_z _ _ _ _ q26)
                          have q30 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q8 q12 1 2) q27 q29
                          let q31 := q12 ^ 3
                          let q32 : (Hy ℝ) := hnatCast c.L
                          let q33 : (Hy ℝ) := hnatCast (c.g ^ 3)
                          let q34 := q32 * q33
                          let q35 : (Hy ℝ) := hnatCast q3
                          let q36 := q32 * q35
                          let q37 : (Tropic.Basis q8) := { base := 25, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q12) fun h => q14)) (Tropic.fork q8 3 (fun h => q28)
                                                             (Tropic.fork q8 4 (fun h => q31) fun h => q32))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q33) (Tropic.fork q8 7 (fun h => q34) fun h => q35)) (Tropic.fork q8 9 (fun h =>
                            q36) (Tropic.fork q8 10 (fun h => q5) fun h => q4))) }
                          have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q37 2 q14 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 3 q28 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 4 q31 25 rfl rfl) (Tropic.Op.powSplit q8 q12 1 2) q30
                          have q39 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q38)
                          have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 25 rfl rfl))) _ q39
                          have q41 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q32 q9) (@Iff.refl _) (@And.left _ _ (@L_trigger G c))
                          have q43 := Tropic.Op.aliasEq q8 q35 q28 (Cash.NSARules.nat_pow c.g 2)
                          have q44 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                          have q45 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q12 _ _ _ 1 1 q44
                          have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                          have q47 := Tropic.X.NF.mul _ q12 q12 q28 _ _ _ (Tropic.Op.powTwo q8 q12) (Tropic.X.NF.atom q8 q12) (Tropic.X.NF.atom q8 q12) q46
                          let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                          have q49 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q48
                          have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                          let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q48
                          have q52 := Tropic.X.NF.scale q8 q28 q35 q51 q51 0 1 0 0 rfl q43 q47 q50
                          have q53 := Tropic.X.D.good q8 true q28 false q35 q51 q52 (trop_hnatCast q3)
                          have q54 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q8 q12 1 2) _ _ (@Tropic.X.D.donePos q8 _ q14 _ (@Tropic.X.D.good q8 _ q14 _ q12 _ (Tropic.X.NF.atom q8 q12) (Cash.NSARules.nat_nonneg c.g)) q19)
                            (Tropic.X.D.donePos _ _ _ _ q53 q47)
                          let q55 := Tropic.Op.mul q8 q12 q31
                          have q56 := Tropic.Step.prod_sign q8 q12 q31 q55 (@Eq.refl (Hy ℝ) q55) false false (Cash.NSARules.nat_nonneg c.g) q54
                          have q57 := Tropic.Op.aliasEq q8 q33 q31 (Cash.NSARules.nat_pow c.g 3)
                          let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                          have q59 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q58
                          have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                          have q61 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q12 _ _ _ 1 2 q44
                          have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                          have q63 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q8 q12 1 2) q19 q47 q62
                          let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q58
                          have q65 := Tropic.X.NF.scale q8 q31 q33 q64 q64 0 1 0 0 (@Eq.refl Bool true) q57 q63 q60
                          have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q72 := fun (q42 : Tropic.Good q8 false false q33) => have q66 := (Tropic.X.D.good q8 true q31 true q33 q64 q65 (Tropic.Step.of_zero q8 q33 true q42) :); have q69 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.negate _ _ _ _ _ q66 q67) q63 q68 :); have q70 := (Tropic.Step.prod_sign q8 q12 q31 q55 (@Eq.refl (Hy ℝ) q55) false true (Cash.NSARules.nat_nonneg c.g) q69 :);
                            (Tropic.Step.prod_nz q8 q12 q31 q55 rfl (Tropic.Step.cmp_z _ _ _ _ q26) q30 (Tropic.Step.sign_zero _ _ q56 q70) :)
                          have q73 := Tropic.Step.prod_nz q8 q32 q33 q34 rfl (Tropic.Step.cmp_z _ _ _ _ q41) q72
                          have q74 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q37 5 q32 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 6 q33 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 7 q34 25 rfl rfl) (@Eq.refl (Hy ℝ) q34) q73
                          have q75 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q74)
                          have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q83 := fun (q76 : Tropic.Good q8 false false q35) => have q78 := (Tropic.X.D.good _ _ q28 _ _ q51 q52 (Tropic.Step.of_zero q8 q35 true q76) :); have q80 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.negate _ _ _ _ _ q78 q79) q47 q77 :); have q81 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q53 q47) q80 :);
                            (Tropic.Step.prod_nz _ q12 q12 _ (Tropic.Op.powTwo q8 q12) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.cmp_z _ _ _ _ q26) q81 :)
                          have q84 := Tropic.Step.prod_nz q8 q32 q35 q36 rfl (Tropic.Step.cmp_z _ _ _ _ q41) q83
                          have q85 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q37 5 q32 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 8 q35 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 9 q36 25 rfl rfl) rfl q84
                          have q89 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good _ _ q33 false _ _ q63 q54) q65
                          have q90 := Tropic.Step.prod_sign q8 q32 q33 q34 rfl false false (Cash.NSARules.nat_nonneg c.L) q89
                          have q91 := Tropic.Op.aliasEq q8 q5 q34 (Cash.NSARules.nat_mul c.L (c.g ^ 3))
                          have q92 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q32 _ _ _ 1 q59
                          have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                          let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q32 (nat_lit 1) q58
                          let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q94
                          have q96 := Tropic.X.NF.mul q8 q32 q33 q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q8)))) q64 q95 (@Eq.refl (Hy ℝ) q34) (Tropic.X.NF.atom q8 q32) q65 q93
                          have q97 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q94
                          have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 (@Eq.refl Bool true)
                          have q99 := Tropic.X.NF.scale q8 q34 q5 q95 q95 0 1 0 0 (@Eq.refl Bool true) q91 q96 q98
                          have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q102 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q94
                          have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q106 := fun (q88 : Tropic.Good q8 false false q5) => have q100 := (Tropic.X.D.good q8 true q34 true q5 q95 q99 (Tropic.Step.of_zero q8 q5 true q88) :); have q104 := (Tropic.X.D.doneNeg q8 true q34 q102 q95
                            (Tropic.X.D.negate q8 true q34 q95 q102 q100 q101) q96 q103 :); (Tropic.Step.prod_nz q8 q32 q33 q34 rfl (Tropic.Step.cmp_z _ _ _ _ q41) q72 (Tropic.Step.sign_zero _ _ q90 q104) :)
                          have q112 := fun (q110 : ¬Tropic.Cmp q8 q25 q12 q14) => have q111 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q19 q110) (Tropic.X.NF.atom q8 q12) :); (Tropic.Step.cmp_z _ _ _ _ q26 q111 :)
                          have q113 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q12 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 2 q14 25 rfl rfl) (Classical.byContradiction q112) (Tropic.Step.cmp_z _ _ _ _ q26)
                            (Tropic.Mag.rootMark q8 q25)
                          have q117 := fun (q114 : ¬Tropic.Cmp q8 q25 q31 q33) => have q115 := (Tropic.X.D.small q8 false q31 false q33 q64 q65 q114 :);
                            (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q8 q12 1 2) q27 q29 (Tropic.X.D.donePos _ _ _ _ q115 q63) :)
                          have q118 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 4 q31 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 6 q33 25 rfl rfl) (Classical.byContradiction q117) q30 (Tropic.Mag.rootMark q8 q25)
                          have q122 := fun (q119 : ¬Tropic.Cmp q8 q25 q34 q5) => have q120 := (Tropic.X.D.small q8 false q34 false q5 q95 q99 q119 :);
                            (Tropic.Step.prod_nz q8 q32 q33 q34 rfl (Tropic.Step.cmp_z _ _ _ _ q41) q72 (Tropic.X.D.donePos _ _ _ _ q120 q96) :)
                          have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 7 q34 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 10 q5 25 rfl rfl) (Classical.byContradiction q122) q73 (Tropic.Mag.rootMark q8 q25)
                          have q130 := fun (q124 : ¬Tropic.Cmp q8 q25 q35 q28) => have q125 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q47 q124) q52 :); have q126 := (Tropic.X.D.good _ _ q28 _ _ q51 q52
                            (Tropic.Step.of_zero q8 q35 true q125) :); have q127 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q126 q79) q47 q77 :); have q128 := (Tropic.Step.sign_zero _ _
                            (Tropic.X.D.donePos _ _ _ _ q53 q47) q127 :); (Tropic.Step.prod_nz _ q12 q12 _ (Tropic.Op.powTwo q8 q12) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.cmp_z _ _ _ _ q26) q128 :)
                          have q131 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 8 q35 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 3 q28 25 rfl rfl) (Classical.byContradiction q130) q83 (Tropic.Mag.rootMark q8 q25)
                          have q133 := Tropic.Op.aliasEq q8 q4 q36 (Cash.NSARules.nat_mul c.L q3)
                          have q134 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q32 _ _ _ 1 q49
                          have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                          let q136 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q32 (nat_lit 1) q48
                          let q137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q136
                          have q138 := Tropic.X.NF.mul q8 q32 q35 q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q8)))) q51 q137 (@Eq.refl (Hy ℝ) q36) (Tropic.X.NF.atom q8 q32) q52 q135
                          have q139 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q136
                          have q140 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 (@Eq.refl Bool true)
                          have q141 := Tropic.X.NF.scale q8 q36 q4 q137 q137 0 1 0 0 (@Eq.refl Bool true) q133 q138 q140
                          have q142 := Tropic.X.D.good q8 true q36 false q4 q137 q141 (trop_hnatCast (c.L * q3))
                          let q143 := Tropic.Op.mul q8 q32 q36
                          have q144 := Tropic.Step.prod_sign q8 q32 q36 q143 (@Eq.refl (Hy ℝ) q143) false false (Cash.NSARules.nat_nonneg c.L) (Tropic.X.D.donePos _ _ _ _ q142 q138)
                          have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q136
                          have q151 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q155 := fun (q132 : ¬Tropic.Cmp q8 q25 q4 q36) => have q145 := (Tropic.X.D.small q8 false q4 false q36 q137 q138 q132 :); have q146 := (Tropic.Step.of_zero q8 q4 true (Tropic.X.D.donePos _ _ _ _ q145 q141) :);
                            have q147 := (Tropic.X.D.good q8 true q36 true q4 q137 q141 q146 :); have q150 := (Tropic.X.D.negate q8 true q36 q137 q149 q147 q148 :); have q152 := (Tropic.X.D.doneNeg q8 true q36 q149 q137 q150 q138 q151 :);
                            have q153 := (Tropic.Step.prod_sign q8 q32 q36 q143 (@Eq.refl (Hy ℝ) q143) false true (Cash.NSARules.nat_nonneg c.L) q152 :);
                            (Tropic.Step.prod_nz _ q32 q36 _ (@Eq.refl (Hy ℝ) q143) (Tropic.Step.cmp_z _ _ _ _ q41) q84 (Tropic.Step.sign_zero _ _ q144 q153) :)
                          have q161 := fun (q156 : Tropic.Good q8 false false q4) => have q157 := (Tropic.X.D.good q8 true q36 true q4 q137 q141 (Tropic.Step.of_zero q8 q4 true q156) :); have q158 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.negate _ _ _ _ _ q157 q148) q138 q151 :); have q159 := (Tropic.Step.prod_sign q8 q32 q36 q143 (@Eq.refl (Hy ℝ) q143) false true (Cash.NSARules.nat_nonneg c.L) q158 :);
                            (Tropic.Step.prod_nz _ q32 q36 _ (@Eq.refl (Hy ℝ) q143) (Tropic.Step.cmp_z _ _ _ _ q41) q84 (Tropic.Step.sign_zero _ _ q144 q159) :)
                          have q162 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 11 q4 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 9 q36 25 rfl rfl) (Classical.byContradiction q155) q161 (Tropic.Mag.rootMark q8 q25)
                          have q163 := Tropic.Mag.plus _ _ _ _ q123 _ (Tropic.Mag.plus _ _ _ _ q131 _ q162)
                          have q164 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q113 _ q118) _ q163
                          have q165 := Tropic.checked q8 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))))) 25 rfl rfl
                          have q167 := fun (q1 : ¬Much 2 q4 q5) => have q87 := (fun (q86 : ¬Tropic.Cmp q8 q25 q5 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q86) :); have q107 := (Tropic.Mag.weak q8 q37 q25 q25 q5 (Tropic.Pack.spot
                            (Nat.pow 25 10)) (Tropic.spot_intro q8 q37 10 q5 25 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q8 q37 11 q4 25 rfl rfl) (Classical.byContradiction q87) q106 (Tropic.Mag.rootMark q8 q25) :);
                            have q108 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q85) _ q107 :); have q109 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q75 _ q108) :);
                            have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q8 q37 1 q12 25 rfl rfl) q26 q11 _ (Tropic.Mag.plus _ _ _ _ q109 _ q164) q165 :);
                            (Tropic.Mag.finish _ _ q166 :)
                          exact Classical.byContradiction q167))

theorem Clock.M_trigger :
    1 ≺ₐ[(c.M:ℝˢ)] G.v ∧ 1 ≺ₐ[(c.S:ℝˢ)] (c.M:ℝˢ) := by
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (M c)
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q2 (hnatCast (N c)) q5) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
     have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (hnatCast (N c)) q5 (@And.left _ _ (@N_trigger G c)) (Tropic.Step.cmp_z _ _ _ _ q6)
     let q8 := Tropic.Step.cost q4 (Scale.v G)
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q10 := Tropic.Op.sub q4 2 (Scale.v G)
     let q11 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (N c)) (Tropic.fork q4 4 (fun h => 2)
       fun h => q10)) }
     have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl)
     have q13 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q12)
     have q14 := Tropic.spot_intro q4 q11 2 (Scale.v G) 11 rfl rfl
     have q18 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _ (@Tropic.spot_intro q4 q11 4 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
       (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 5 q10 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 q11 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q20 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
     have q21 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q11 5 q10 11 rfl rfl) q20
     have q24 := fun (q17 : ¬Tropic.Promo q4 true q5 (Scale.v G)) => have q19 := (Tropic.Lin.ofNotPromo q4 q11 q5 true (Scale.v G) (Tropic.Pack.spot (Nat.pow 11 2)) q14 q17 :); have q22 := (Tropic.Lin.plus q4 q11 true q5 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q21 :);
       (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q22) 1 (@Tropic.checked q4 q11 _ 11 rfl rfl)
          (Tropic.Step.pos_one q4) :)
     have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
     let q26 := Tropic.Step.two q4
     have q29 := Tropic.spot_intro q4 q11 3 (hnatCast (N c)) 11 rfl rfl
     have q32 := fun (q30 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q30)
     have q37 := fun (q28 : Tropic.Cmp q4 q26 q8 q5) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) q28 q32 (Tropic.Mag.twoMark q4 q2) :);
       have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q13 _ q33) (@Tropic.checked q4 q11 _ 11 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _
       (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (@And.left _ _ (@N_trigger G c)) (Tropic.Step.cmp_z _ _ _ _ q6) q34 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) _ _ q29 q6 q7 _ q35
       (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :)
     have q38 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q4 q11 0 q8 11 rfl rfl) _ _ q14 (Tropic.Step.cost_ub _ _ q37) q32 (Tropic.Mag.twoMark q4 q2)
     have q43 := fun (q1 : ¬Much q2 1 (Scale.v G)) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 q2 (Scale.v G) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _
       (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_link _ q26 _ _ q25 q7) (Tropic.Mag.rootMark q4 q2) :); have q39 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q27 _ q38) :);
       have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q39 (@Tropic.checked q4 q11 _ 11 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q4 q11 1 q5 11 rfl rfl)
       (And.left (@N_trigger G c)) (Tropic.Step.cmp_z _ _ _ _ q6) q40 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@And.right _ _ (@N_trigger G c))) q7 _ q41 (@Tropic.checked q4 q11 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
     exact Classical.byContradiction q43)
  · apply two_gap <;> (first
                       | (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Hy ℝ) := hnatCast (c.L * c.g)
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Tropic.Step.one q4
                          let q7 := Tropic.Op.sub q4 q5 q2
                          let q8 := Tropic.Step.two q4
                          let q9 : (Hy ℝ) := hnatCast c.L
                          have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.left _ _ (@L_trigger G c))
                          let q11 : (Hy ℝ) := hnatCast c.g
                          have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q11 q5) (@Iff.refl _) (@And.left _ _ (@g_trigger G c))
                          let q13 := q9 * q11
                          have q14 := Tropic.Step.prod_sign q4 q9 q11 q13 rfl false false (Cash.NSARules.nat_nonneg c.L) (Cash.NSARules.nat_nonneg c.g)
                          have q15 := Tropic.Op.aliasEq q4 q2 q13 (Cash.NSARules.nat_mul c.L c.g)
                          let q16 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                          have q17 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q16
                          have q18 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q9 _ _ _ 1 q17
                          have q19 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                          let q20 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) q16
                          let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q20
                          have q22 := Tropic.X.NF.mul q4 q9 q11 q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                            (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q16) q21 (@Eq.refl (Hy ℝ) q13) (Tropic.X.NF.atom q4 q9) (Tropic.X.NF.atom q4 q11) q19
                          have q23 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q20
                          have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 (@Eq.refl Bool true)
                          have q25 := Tropic.X.NF.scale q4 q13 q2 q21 q21 0 1 0 0 (@Eq.refl Bool true) q15 q22 q24
                          have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q27 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                          have q28 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ)
                            (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q20) q21 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) q26 q27
                          have q29 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q2) (Tropic.X.NF.one q4) q25 q28
                          have q30 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q20) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q4)))
                          have q31 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q5) q29 (Tropic.X.NF.one q4) q30
                          have q32 := Tropic.X.G.mul _ _ _ _ _ (XRTrop.hnat c.L) (XRTrop.hnat c.g) rfl
                          have q33 := Tropic.X.G.sub _ _ q5 _ _ (Tropic.X.G.one q4 XRTrop.discrete) (Tropic.X.G.multiple _ _ _ _ _ q32 q15) (Tropic.Op.subRow q4 q5 q2)
                          have q37 := fun (q6 : ¬Tropic.Good q4 true true q7) => have q34 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q33 rfl) q6 :); have q35 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.good _ true q13 false _ _ q31 q34) q22 q26 :); (Tropic.Step.prod_nz q4 q9 q11 q13 rfl (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Step.sign_zero _ _ q14 q35) :)
                          have q38 := @Iff.mpr (1 ≤ q2) (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q2) (Classical.byContradiction q37)
                          exact Classical.byContradiction (fun (q1 : ¬1 ≤ q2) => q1 q38))
                       | (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 : (Hy ℝ) := hnatCast (c.L * c.g)
                          let q4 := c.g ^ 2
                          let q5 : (Hy ℝ) := hnatCast (c.L * q4)
                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                          let q9 := Tropic.Step.one q8
                          have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                          let q12 : (Hy ℝ) := hnatCast c.g
                          let q13 := Tropic.Step.two q8
                          have q14 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q12 q9) (@Iff.refl _) (@And.left _ _ (@g_trigger G c))
                          let q15 := q12 ^ 2
                          have q16 := Tropic.Step.prod_nz q8 q12 q12 q15 (Tropic.Op.powTwo q8 q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Step.cmp_z _ _ _ _ q14)
                          let q17 : (Hy ℝ) := hnatCast c.L
                          let q18 : (Hy ℝ) := hnatCast q4
                          let q19 := q17 * q18
                          let q20 := q17 * q12
                          let q21 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q12) (Tropic.fork q8 2 (fun h => q15) fun h => q17)) (Tropic.fork q8 5
                            (Tropic.fork q8 4 (fun h => q18) fun h => q19) (Tropic.fork q8 6 (fun h => q20) (Tropic.fork q8 7 (fun h => q5) fun h => q3))) }
                          have q22 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q21 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 2 q15 21 rfl rfl) (Tropic.Op.powTwo q8 q12) q16
                          have q23 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q22)
                          have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 21 rfl rfl))) _ q23
                          have q25 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q17 q9) (@Iff.refl _) (@And.left _ _ (@L_trigger G c))
                          have q27 := Tropic.Op.aliasEq q8 q18 q15 (Cash.NSARules.nat_pow c.g 2)
                          have q28 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                          have q29 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q12 _ _ _ 1 1 q28
                          have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                          have q31 := Tropic.X.NF.mul _ q12 q12 q15 _ _ _ (Tropic.Op.powTwo q8 q12) (Tropic.X.NF.atom q8 q12) (Tropic.X.NF.atom q8 q12) q30
                          let q32 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                          have q33 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q32
                          have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                          let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q32
                          have q36 := Tropic.X.NF.scale q8 q15 q18 q35 q35 0 1 0 0 rfl q27 q31 q34
                          have q39 := fun (q26 : ¬Tropic.Cmp q8 q13 q15 q18) => have q37 := (Tropic.X.D.small q8 false q15 false q18 q35 q36 q26 :);
                            (Tropic.Step.prod_nz q8 q12 q12 q15 (Tropic.Op.powTwo q8 q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.X.D.donePos _ _ _ _ q37 q31) :)
                          have q40 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q16
                          have q41 := Tropic.Step.prod_nz q8 q17 q18 q19 rfl (Tropic.Step.cmp_z _ _ _ _ q25) q40
                          have q42 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q21 3 q17 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 4 q18 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 5 q19 21 rfl rfl) (@Eq.refl (Hy ℝ) q19) q41
                          have q43 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q42)
                          have q44 := Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.ofUnit q8 q21 q13 _ (@Tropic.Mag.ofMul q8 q21 q17 _ (Tropic.spot_intro q8 q21 3 q17 21 rfl rfl) q12 _ (Tropic.spot_intro q8 q21 1 q12 21 rfl rfl) q20 _
                            (@Tropic.spot_intro q8 q21 6 q20 21 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q17 q12 q20 rfl (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.cmp_z _ _ _ _ q14))))
                          have q48 := Tropic.Step.prod_sign q8 q17 q18 q19 rfl false false (Cash.NSARules.nat_nonneg c.L) (trop_hnatCast q4)
                          have q49 := Tropic.Op.aliasEq q8 q5 q19 (Cash.NSARules.nat_mul c.L q4)
                          have q50 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q33
                          have q51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                          let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) q32
                          let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q52
                          have q54 := Tropic.X.NF.mul q8 q17 q18 q19 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q8)))) q35 q53 (@Eq.refl (Hy ℝ) q19) (Tropic.X.NF.atom q8 q17) q36 q51
                          have q55 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q52
                          have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 (@Eq.refl Bool true)
                          have q57 := Tropic.X.NF.scale q8 q19 q5 q53 q53 0 1 0 0 (@Eq.refl Bool true) q49 q54 q56
                          have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q52
                          have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q64 := fun (q47 : Tropic.Good q8 false false q5) => have q58 := (Tropic.X.D.good q8 true q19 true q5 q53 q57 (Tropic.Step.of_zero q8 q5 true q47) :); have q62 := (Tropic.X.D.doneNeg q8 true q19 q60 q53
                            (Tropic.X.D.negate q8 true q19 q53 q60 q58 q59) q54 q61 :); (Tropic.Step.prod_nz q8 q17 q18 q19 rfl (Tropic.Step.cmp_z _ _ _ _ q25) q40 (Tropic.Step.sign_zero _ _ q48 q62) :)
                          have q66 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 2 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 4 q18 21 rfl rfl) (Classical.byContradiction q39) q16 (Tropic.Mag.rootMark q8 q13)
                          have q70 := fun (q67 : ¬Tropic.Cmp q8 q13 q19 q5) => have q68 := (Tropic.X.D.small q8 false q19 false q5 q53 q57 q67 :);
                            (Tropic.Step.prod_nz q8 q17 q18 q19 rfl (Tropic.Step.cmp_z _ _ _ _ q25) q40 (Tropic.X.D.donePos _ _ _ _ q68 q54) :)
                          have q71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 5 q19 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 7 q5 21 rfl rfl) (Classical.byContradiction q70) q41 (Tropic.Mag.rootMark q8 q13)
                          have q73 := Tropic.Step.prod_nz q8 q17 q12 q20 rfl (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.cmp_z _ _ _ _ q14)
                          have q74 := Tropic.Op.aliasEq q8 q3 q20 (Cash.NSARules.nat_mul c.L c.g)
                          let q75 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                          have q76 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q75
                          have q77 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q76
                          have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                          let q79 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q75
                          let q80 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) q75
                          let q81 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q80
                          have q82 := Tropic.X.NF.mul q8 q17 q12 q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q8)))) q79 q81 (@Eq.refl (Hy ℝ) q20) (Tropic.X.NF.atom q8 q17) (Tropic.X.NF.atom q8 q12) q78
                          have q83 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q80
                          have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 (@Eq.refl Bool true)
                          have q85 := Tropic.X.NF.scale q8 q20 q3 q81 q81 0 1 0 0 (@Eq.refl Bool true) q74 q82 q84
                          have q86 := Tropic.X.D.good q8 true q20 false q3 q81 q85 (trop_hnatCast (c.L * c.g))
                          let q87 := Tropic.Op.mul q8 q17 q20
                          have q88 := Tropic.Step.prod_sign q8 q17 q20 q87 (@Eq.refl (Hy ℝ) q87) false false (Cash.NSARules.nat_nonneg c.L) (Tropic.X.D.donePos _ _ _ _ q86 q82)
                          have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q92 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q80
                          have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q98 := fun (q72 : ¬Tropic.Cmp q8 q13 q3 q20) => have q89 := (Tropic.X.D.small q8 false q3 false q20 q81 q82 q72 :); have q90 := (Tropic.Step.of_zero q8 q3 true (Tropic.X.D.donePos _ _ _ _ q89 q85) :);
                            have q93 := (Tropic.X.D.negate q8 true q20 q81 q92 (Tropic.X.D.good q8 true q20 true q3 q81 q85 q90) q91 :); have q95 := (Tropic.X.D.doneNeg q8 true q20 q92 q81 q93 q82 q94 :);
                            have q96 := (Tropic.Step.prod_sign q8 q17 q20 q87 (@Eq.refl (Hy ℝ) q87) false true (Cash.NSARules.nat_nonneg c.L) q95 :);
                            (Tropic.Step.prod_nz _ q17 q20 _ (@Eq.refl (Hy ℝ) q87) (Tropic.Step.cmp_z _ _ _ _ q25) q73 (Tropic.Step.sign_zero _ _ q88 q96) :)
                          have q104 := fun (q99 : Tropic.Good q8 false false q3) => have q100 := (Tropic.X.D.good q8 true q20 true q3 q81 q85 (Tropic.Step.of_zero q8 q3 true q99) :); have q101 := (Tropic.X.D.doneNeg _ _ _ _ _
                            (Tropic.X.D.negate _ _ _ _ _ q100 q91) q82 q94 :); have q102 := (Tropic.Step.prod_sign q8 q17 q20 q87 (@Eq.refl (Hy ℝ) q87) false true (Cash.NSARules.nat_nonneg c.L) q101 :);
                            (Tropic.Step.prod_nz _ q17 q20 _ (@Eq.refl (Hy ℝ) q87) (Tropic.Step.cmp_z _ _ _ _ q25) q73 (Tropic.Step.sign_zero _ _ q88 q102) :)
                          have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 8 q3 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 6 q20 21 rfl rfl) (Classical.byContradiction q98) q104 (Tropic.Mag.rootMark q8 q13)
                          have q108 := Tropic.checked q8 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 21 8)))))))) 21 rfl rfl
                          have q110 := fun (q1 : ¬Much 2 q3 q5) => have q46 := (fun (q45 : ¬Tropic.Cmp q8 q13 q5 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q65 := (Tropic.Mag.weak q8 q21 q13 q13 q5 (Tropic.Pack.spot (Nat.pow 21 7))
                            (Tropic.spot_intro q8 q21 7 q5 21 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q8 q21 8 q3 21 rfl rfl) (Classical.byContradiction q46) q64 (Tropic.Mag.rootMark q8 q13) :);
                            have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) _ (Tropic.Mag.plus _ _ _ _ q71 _ q105) :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q44) _ q106 :);
                            have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 0 q9 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 1 q12 21 rfl rfl) q14 q11 _ q107 q108 :); (Tropic.Mag.finish _ _ q109 :)
                          exact Classical.byContradiction q110))

theorem Clock.S_trigger :
    1 ≺ₐ[(c.S:ℝˢ)] G.v ∧ 1 ≺ₐ[(c.q:ℝˢ)] (c.S:ℝˢ) := by
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (M c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@M_trigger G c))
     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (S c)) (hnatCast (M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@M_trigger G c))
     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => hnatCast (M c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast (M c))) fun h => Scale.v G) }) 1
       (hnatCast (M c)) 7 rfl rfl
     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => hnatCast (M c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast (M c))) fun h => Scale.v G) }) 2
       (Tropic.Step.cost q4 (hnatCast (M c))) 7 rfl rfl
     have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (S c)) (hnatCast (M c)))
     have q12 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (hnatCast (M c))) (Tropic.Step.cmp_z _ _ _ _ q8) q11
     have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q12
     have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
     have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => hnatCast (M c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast (M c))) fun h => Scale.v G) }) 0
       (Tropic.Step.one q4) 7 rfl rfl
     have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => hnatCast (M c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast (M c))) fun h => Scale.v G) }) 3
       (Scale.v G) 7 rfl rfl
     have q18 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (hnatCast (S c)) (hnatCast (M c)))
     have q20 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => hnatCast (M c)) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (hnatCast (M c))) fun h => Scale.v G) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 3))))) 7 rfl rfl
     have q23 := fun (q1 : ¬Much (hnatCast (S c)) 1 (Scale.v G)) => have q5 := (fun (q2 : ¬Tropic.Cmp q4 (hnatCast (S c)) (Scale.v G) (Tropic.Step.one q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q7 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q5) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@And.right _ _ (@M_trigger G c))) q7 _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q16 (Classical.byContradiction q5) (Tropic.Step.cmp_z _ _ _ _ q6)
       (Tropic.Mag.leftMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q6 q7 _ q19 q20 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q21) :)
     exact Classical.byContradiction q23)
  · apply two_gap <;> (first
                       | (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Hy ℝ) := hnatCast c.L
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Tropic.Step.one q4
                          let q7 := Tropic.Op.sub q4 q5 q2
                          have q8 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q9 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                          have q10 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q8 q9
                          have q11 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q2) (Tropic.X.NF.one q4) (Tropic.X.NF.atom q4 q2) q10
                          have q12 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                            (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                          have q13 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q5) q11 (Tropic.X.NF.one q4) q12
                          have q14 := Tropic.X.G.sub _ _ q5 _ _ (Tropic.X.G.one q4 XRTrop.discrete) (XRTrop.hnat c.L) (Tropic.Op.subRow q4 q5 q2)
                          have q18 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 q5) (@Iff.refl _) (@And.left _ _ (@L_trigger G c))
                          have q19 := fun (q6 : ¬Tropic.Good q4 true true q7) => have q15 := (Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q14 rfl) q6 :); have q16 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ true q2 false _ _ q13 q15)
                            (Tropic.X.NF.atom q4 q2) q8 :); have q17 := (Tropic.Step.sign_zero q4 q2 (Cash.NSARules.nat_nonneg c.L) q16 :); (Tropic.Step.cmp_z _ _ _ _ q18 q17 :)
                          have q20 := @Iff.mpr (1 ≤ q2) (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q2) (Classical.byContradiction q19)
                          exact Classical.byContradiction (fun (q1 : ¬1 ≤ q2) => q1 q20))
                       | (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 : (Hy ℝ) := hnatCast c.L
                          let q4 : (Hy ℝ) := hnatCast (c.L * c.g)
                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                          let q8 := Tropic.Step.one q7
                          have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                          let q11 := Tropic.Step.two q7
                          have q12 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q3 q8) (@Iff.refl _) (@And.left _ _ (@L_trigger G c))
                          let q13 : (Hy ℝ) := hnatCast c.g
                          have q14 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q13 q8) (@Iff.refl _) (@And.left _ _ (@g_trigger G c))
                          let q15 := q3 * q13
                          have q16 := Tropic.Step.prod_nz q7 q3 q13 q15 rfl (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Step.cmp_z _ _ _ _ q14)
                          let q17 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q13) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q15) fun h => q4)) }
                          have q18 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q17 2 q3 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q15 11 rfl rfl) (@Eq.refl (Hy ℝ) q15) q16
                          have q19 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q18)
                          have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 11 rfl rfl))) _ q19
                          have q24 := Tropic.Step.prod_sign q7 q3 q13 q15 rfl false false (Cash.NSARules.nat_nonneg c.L) (Cash.NSARules.nat_nonneg c.g)
                          have q25 := Tropic.Op.aliasEq q7 q4 q15 (Cash.NSARules.nat_mul c.L c.g)
                          let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                          have q27 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q26
                          have q28 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q3 _ _ _ 1 q27
                          have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                          let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) q26
                          let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q30
                          have q32 := Tropic.X.NF.mul q7 q3 q13 q15 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                            (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q26) q31 (@Eq.refl (Hy ℝ) q15) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q13) q29
                          have q33 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q30
                          have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                          have q35 := Tropic.X.NF.scale q7 q15 q4 q31 q31 0 1 0 0 (@Eq.refl Bool true) q25 q32 q34
                          have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q42 := fun (q23 : Tropic.Good q7 false false q4) => have q36 := (Tropic.X.D.good q7 true q15 true q4 q31 q35 (Tropic.Step.of_zero q7 q4 true q23) :); have q38 := (Tropic.X.D.negate q7 true q15 q31
                            (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q30) q36 q37 :); have q40 := (Tropic.X.D.doneNeg q7 true q15 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q30) q31 q38 q32 q39 :);
                            (Tropic.Step.prod_nz q7 q3 q13 q15 rfl (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Step.sign_zero _ _ q24 q40) :)
                          have q47 := fun (q44 : ¬Tropic.Cmp q7 q11 q15 q4) => have q45 := (Tropic.X.D.small q7 false q15 false q4 q31 q35 q44 :);
                            (Tropic.Step.prod_nz q7 q3 q13 q15 rfl (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.X.D.donePos _ _ _ _ q45 q32) :)
                          have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 3 q15 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 4 q4 11 rfl rfl) (Classical.byContradiction q47) q16 (Tropic.Mag.rootMark q7 q11)
                          have q50 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 3))))))) 11 rfl rfl
                          have q52 := fun (q1 : ¬Much 2 q3 q4) => have q22 := (fun (q21 : ¬Tropic.Cmp q7 q11 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q7 q17 4 q4 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q3 11 rfl rfl) (Classical.byContradiction q22) q42 (Tropic.Mag.rootMark q7 q11) :); have q49 := (Tropic.Mag.plus _ _ _ _ q20 _
                            (Tropic.Mag.plus _ _ _ _ q43 _ q48) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl) q14 q10 _ q49 q50 :);
                            (Tropic.Mag.finish _ _ q51 :)
                          exact Classical.byContradiction q52))

theorem Clock.q_trigger :
    1 ≺ₐ[(c.q:ℝˢ)] G.v ∧ 1 ≺ (c.q:ℝˢ) := by
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
     have qq6 := @Iff.mp _ (¬Tropic.Cmp qq4 (hnatCast (S c)) (Scale.v G) (Tropic.Step.one qq4)) (@Iff.refl _) (@And.left _ _ (@S_trigger G c))
     have qq8 := @Iff.mp _ (¬Tropic.Cmp qq4 (hnatCast (q c)) (hnatCast (S c)) (Tropic.Step.one qq4)) (@Iff.refl _) (@And.right _ _ (@S_trigger G c))
     have qq9 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) fun h => hnatCast (S c)) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 (hnatCast (S c))) fun h =>
       Scale.v G) }) 1 (hnatCast (S c)) 7 rfl rfl
     have qq10 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) fun h => hnatCast (S c)) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 (hnatCast (S c))) fun h =>
       Scale.v G) }) 2 (Tropic.Step.cost qq4 (hnatCast (S c))) 7 rfl rfl
     have qq11 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (hnatCast (q c)) (hnatCast (S c)))
     have qq12 := Tropic.Mag.weak _ _ _ (Tropic.Step.two qq4) _ _ qq9 _ _ qq10 (Tropic.Step.cost_lb qq4 (hnatCast (S c))) (Tropic.Step.cmp_z _ _ _ _ qq8) qq11
     have qq13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark qq4 _ _ _ (@Tropic.Mag.rootMark qq4 _))) _ qq12
     have qq14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl))) _ qq13
     have qq16 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) fun h => hnatCast (S c)) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 (hnatCast (S c))) fun h =>
       Scale.v G) }) 0 (Tropic.Step.one qq4) 7 rfl rfl
     have qq17 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) fun h => hnatCast (S c)) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 (hnatCast (S c))) fun h =>
       Scale.v G) }) 3 (Scale.v G) 7 rfl rfl
     have qq18 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (hnatCast (q c)) (hnatCast (S c)))
     have qq20 := Tropic.checked qq4 ({ base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Tropic.Step.one qq4) fun h => hnatCast (S c)) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 (hnatCast (S c))) fun h =>
       Scale.v G) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 3))))) 7 rfl rfl
     have qq23 := fun (qq1 : ¬Much (hnatCast (q c)) 1 (Scale.v G)) => have qq5 := (fun (qq2 : ¬Tropic.Cmp qq4 (hnatCast (q c)) (Scale.v G) (Tropic.Step.one qq4)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq2) :);
       have qq7 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq5) (Tropic.Step.cmp_z _ _ _ _ qq6) :); have qq15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@S_trigger G c))) qq7 _ qq14 (@Tropic.checked qq4 _ _ 7 rfl rfl) :); have qq19 := (Tropic.Mag.weak _ _ _ _ _ _ qq17 _ _ qq16
       (Classical.byContradiction qq5) (Tropic.Step.cmp_z _ _ _ _ qq6) (Tropic.Mag.leftMark _ _ _ _ qq18) :); have qq21 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq16 _ _ qq17 qq6 qq7 _ qq19 qq20 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq15 qq21) :)
     exact Classical.byContradiction qq23)
  · (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     have qq7 := @Iff.mp _ (¬Tropic.Cmp qq5 (hnatCast c.L) (hnatCast (q c)) (Tropic.Step.one qq5)) (@Iff.refl _) (@And.right _ _ (@L_trigger G c))
     have qq9 := Tropic.spot_intro qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => hnatCast (q c) }) 0 (Tropic.Step.one qq5) 5 rfl rfl
     have qq10 := Tropic.spot_intro qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => hnatCast (q c) }) 1 (hnatCast (q c)) 5 rfl rfl
     have qq12 := Tropic.checked qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => Tropic.Step.one qq5) fun h => hnatCast (q c) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
     have qq14 := fun (qq1 : @Not (@Much (Hy ℝ) _ _ 2 1 (hnatCast (q c)))) => have qq6 := (fun (qq3 : ¬Tropic.Cmp qq5 (Tropic.Step.two qq5) (hnatCast (q c)) (Tropic.Step.one qq5)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq3) :);
       have qq8 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq6) (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq11 := (Tropic.Mag.weak _ _ _ _ _ _ qq10 _ _ qq9 (Classical.byContradiction qq6) (Tropic.Step.cmp_z _ _ _ _ qq7)
       (Tropic.Mag.twoMark qq5 (hnatCast c.L)) :); have qq13 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq9 _ _ qq10 qq7 qq8 _ qq11 qq12 :); (Tropic.Mag.finish _ _ qq13 :)
     exact Classical.byContradiction qq14)

theorem Clock.t_trigger : (c.t:ℝˢ) = (c.L:ℝˢ)*c.g := hnatCast_mul _ _

/-- Polynomial rate in residue notation. -/
def Clock.d : G.R := G.res c.q

/-! Use `open scoped Clock` to enable the triggers. -/
open scoped Clock

example : 1 ≺ c.d := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q3 : (Hy ℝ) := hnatCast (Clock.q c)
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Tropic.Step.one q6
                         have q10 := fun (q8 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q8)
                         have q11 := Tropic.Step.cmp_link q6 (Scale.v G) 2 q7 (@Scale.R.mod G 2) q10
                         have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                         let q13 := Tropic.Step.two q6
                         let q14 := Scale.R.val (Scale.res G q3)
                         let q15 := q3 - q14
                         let q16 := Tropic.Step.cost q6 2
                         let q17 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => Scale.v G)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h => q14) (Tropic.fork q6 7 (fun h => q16) fun h => 2))) }
                         have q18 := Tropic.spot_intro q6 q17 4 (Tropic.Step.cost q6 (Scale.v G)) 7 rfl rfl
                         have q19 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 (Scale.v G))
                         have q20 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q17 3 (Scale.v G) 7 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q12) q19
                         have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q20
                         have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 7 rfl rfl))) _ q21
                         have q23 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                         have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 (Scale.v G) 7 rfl rfl) q12 q11 _ q22 q23
                         have q25 := Tropic.spot_intro q6 q17 5 (Tropic.Step.cost q6 q3) 7 rfl rfl
                         have q26 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q3 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                         have q27 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q26) q19
                         have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q17 _ q3 _ (@Tropic.spot_intro q6 q17 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q27
                         have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofOne q6 q17 _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl))) _ q28
                         have q32 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) q4 q11 _ q29
                           (@Tropic.checked q6 q17 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q30) :)
                         have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q32)
                         have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q33
                         have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl)
                         have q43 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q42)
                         have q47 := fun (q45 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
                         have q53 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2)
                         have q55 := fun (q49 : ¬Tropic.Cmp q6 q13 2 q7) => have q50 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) q49 :); have q51 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 7 1))) q50 2 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.rscale q6 q17 _ _
                           (Tropic.spot_intro q6 q17 8 2 7 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) 1 2 (Tropic.Op.castRow q6 2)))) _ q51 :);
                           (Tropic.Lin.finish q6 q17 true 2 true (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.spot_intro q6 q17 8 2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 7 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 2)) q52 0
                              (@Tropic.checked q6 q17 _ 7 rfl rfl) q53 :)
                         have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 2 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) (Classical.byContradiction q55) q10 (Tropic.Mag.rootMark q6 q13)
                         have q62 := fun (q44 : ¬Tropic.Cmp q6 q13 q16 q7) => have q48 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q17 7 q16 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 8 2 7 rfl rfl)
                           (Tropic.Step.cost_ub _ _ q44) q47 (Tropic.Mag.rootMark q6 q13) :); have q57 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q48 _ q56) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _
                           (Tropic.spot_intro q6 q17 7 q16 7 rfl rfl) _ q57 (@Tropic.checked q6 q17 _ 7 rfl rfl) :); have q59 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q16 7 rfl rfl) q58 :);
                           have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q42) _ q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _
                           (Tropic.spot_intro q6 q17 7 q16 7 rfl rfl) q44 q11 _ q60 (@Tropic.checked q6 q17 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                         have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q16 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) (Classical.byContradiction q62) q47 (Tropic.Mag.rootMark q6 q13)
                         have q64 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q16 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q63) (@Tropic.checked q6 q17 _ 7 rfl rfl)
                         have q75 := fun (q73 : Tropic.Good q6 true true q3) => have q74 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Clock.q c)) q73 :); (Tropic.Step.cmp_z _ _ _ _ q26 q74 :)
                         have q80 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) q26 q11
                         have q82 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                         have q84 := fun (q1 : ¬Much 2 1 (Clock.d c)) => have q39 := (fun (q37 : ¬Grow 2 (Clock.d c) 1) => q1 (Iff.mpr (Iff.refl (¬Grow 2 (Clock.d c) 1)) q37) :); have q40 := (@Iff.mp _ (Tropic.Cmp q6 2 q14 q7)
                           (@RTrop.grow G 2 (Clock.d c) 1) (Classical.byContradiction q39) :); have q68 := (fun (q36 : Tropic.Promo q6 true q3 q14) => have q41 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36)
                           (Tropic.Step.cmp_z _ _ _ _ q26) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 q14 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) q40 q41 q64 :);
                           have q66 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q14 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q36) (Tropic.Step.cmp_z _ _ _ _ q26)
                           (Tropic.Mag.rootMark q6 q13) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) q26 q11 _ (Tropic.Mag.plus _ _ _ _ q65 _ q66)
                           (@Tropic.checked q6 q17 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 q14 7 rfl rfl) q68 :); have q77 := (fun
                           (q35 : ¬Tropic.Promo q6 true q3 q15) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q15 7 rfl rfl) q35 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 7 6))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q3 _ (@Tropic.Lin.radd q6 q17 q15 _
                           (@Tropic.spot_intro q6 q17 0 q15 7 rfl rfl) q14 _ (@Tropic.spot_intro q6 q17 6 q14 7 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q71 :);
                           (Tropic.Lin.finish q6 q17 true q3 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                           (Tropic.Pack.spot (Nat.pow 7 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 7 0))))) q72 0 (@Tropic.checked q6 q17 _ 7 rfl rfl) q75 :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :); have q79 := (Tropic.Step.cmp_link _ q13 _ _ q78
                           (Tropic.Step.cmp_z _ _ _ _ q26) :); have q81 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q17 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q15 7 rfl rfl) q78 (Tropic.Step.cmp_z _ _ _ _ q26)
                           (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q15 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) q34 q79 _
                           (Tropic.Mag.plus _ _ _ _ q80 _ q81) q82 :); (Tropic.Mag.finish _ _ q83 :)
                         exact Classical.byContradiction q84)

set_option maxHeartbeats 4000000 in
example : G.Mod (((c.q*c.t:ℕˢ):ℝˢ) + c.t) := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Hy ℝ) := hnatCast (Clock.q c * Clock.t c)
                                                 let q3 : (Hy ℝ) := hnatCast (Clock.t c)
                                                 let q4 := q2 + q3
                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                 let q8 := Tropic.Step.two q7
                                                 have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q10 := Tropic.Step.one q7
                                                 have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                 have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                                 have q14 := Tropic.X.NF.scale q7 q10 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ)
                                                   (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) 0 2 1 0 rfl (Tropic.Op.castRow q7 2) (Tropic.X.NF.one q7) q13
                                                 have q17 := fun (q5 : ¬Tropic.Cmp q7 q8 2 q10) => have q11 := (Tropic.X.D.small _ false _ false q10 _ (Tropic.X.NF.one q7) q5 :); have q15 := (Tropic.X.D.donePos _ _ _ _
                                                   (Tropic.X.D.scale _ _ _ _ _ _ _ _ q11 q13) q14 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q15) :)
                                                 have q20 := fun (q18 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q18)
                                                 have q21 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q20
                                                 let q22 : (Hy ℝ) := hnatCast (Clock.q c)
                                                 have q23 := @Iff.mp _ (¬Tropic.Cmp q7 q22 (Scale.v G) q10) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                 let q24 : (Hy ℝ) := hnatCast c.L
                                                 let q25 : (Hy ℝ) := hnatCast c.g
                                                 let q26 := q24 * q25
                                                 let q27 := q22 * q3
                                                 let q28 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q7
                                                                                    (Scale.v G))) (Tropic.fork q7 3 (fun h => q22) (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q22) fun h => q4))) (Tropic.fork q7 8 (Tropic.fork q7 6
                                                   (fun h => q24) (Tropic.fork q7 7 (fun h => q25) fun h => q26)) (Tropic.fork q7 9 (fun h => Tropic.Step.cost q7 q24) (Tropic.fork q7 10 (fun h => q3) fun h => q27))) }
                                                 have q29 := Tropic.spot_intro q7 q28 1 (Scale.v G) 25 rfl rfl
                                                 have q30 := Tropic.spot_intro q7 q28 2 (Tropic.Step.cost q7 (Scale.v G)) 25 rfl rfl
                                                 let q31 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q22 q24) (Scale.v G)
                                                 have q32 := Tropic.Mag.weak _ _ _ q8 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q7 q31)
                                                 have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 2 _ 25 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (@Tropic.Mag.rootMark q7 _))) _ q32
                                                 have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q10 25 rfl rfl))) _ q33
                                                 have q35 := Tropic.checked q7 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 25 1))))))) 25 rfl rfl
                                                 have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q10 25 rfl rfl) _ _ q29 q23 q21 _ q34 q35
                                                 have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q28 0 q10 25 rfl rfl)
                                                 have q38 := Tropic.spot_intro q7 q28 4 (Tropic.Step.cost q7 q22) 25 rfl rfl
                                                 have q39 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q31 _ _ (@Tropic.Mag.rootMark q7 q31))
                                                 have q40 := Tropic.Mag.marked q7 q28 q31 q22 (Tropic.Pack.spot (Nat.pow 25 4)) q38 q39
                                                 have q41 := @Iff.mp _ (¬Tropic.Cmp q7 q24 q22 q10) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                                 have q42 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q28 3 q22 25 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q7 q31)
                                                 have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q37) _ (Tropic.Mag.plus _ _ _ _ q40 _ q42)
                                                 have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 3 q22 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (@Clock.L_trigger G c))) q21 _ q43 (@Tropic.checked q7 q28 _ 25 rfl rfl)
                                                 have q45 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q24 q10) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                 have q46 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q25 q10) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                 have q47 := Tropic.Step.prod_nz q7 q24 q25 q26 rfl (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                 have q48 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q28 6 q24 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 7 q25 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 8 q26 25 rfl rfl) (@Eq.refl
                                                   (Hy ℝ) q26) q47
                                                 have q49 := Tropic.spot_intro q7 q28 9 (Tropic.Step.cost q7 q24) 25 rfl rfl
                                                 have q50 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q31 _ _ (@Tropic.Mag.rootMark q7 q31))
                                                 have q51 := Tropic.Mag.marked q7 q28 q31 q24 (Tropic.Pack.spot (Nat.pow 25 9)) q49 q50
                                                 have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q48) _ (Tropic.Mag.times _ _ _ _ q51 2)
                                                 have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q37) _ q52
                                                 let q55 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                 have q56 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q55
                                                 have q57 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q22 _ _ _ 1 q56
                                                 have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                                 let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q55
                                                 let q60 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 (nat_lit 1) q55
                                                 let q61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q60
                                                 have q62 := Tropic.X.NF.mul q7 q22 q3 q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                   (Tropic.X.NF.setup q7)))) q59 q61 (@Eq.refl (Hy ℝ) q27) (Tropic.X.NF.atom q7 q22) (Tropic.X.NF.atom q7 q3) q58
                                                 have q65 := Tropic.Step.prod_sign q7 q24 q25 q26 rfl false false (Cash.NSARules.nat_nonneg c.L) (Cash.NSARules.nat_nonneg c.g)
                                                 let q66 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                 have q67 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q66
                                                 have q68 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q24 _ _ _ 1 q67
                                                 have q69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                                 let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                 let q71 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 (nat_lit 1) q66
                                                 let q72 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q71
                                                 have q73 := Tropic.X.NF.mul q7 q24 q25 q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q70) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q66) q72 (@Eq.refl
                                                   (Hy ℝ) q26) (Tropic.X.NF.atom q7 q24) (Tropic.X.NF.atom q7 q25) q69
                                                 have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q59
                                                 have q76 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q71) q59 q72 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q59 q74 q75
                                                 have q77 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q26) (Tropic.X.NF.atom q7 q3) q73 q76
                                                 have q78 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q26) (@Clock.t_trigger G c))
                                                 have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q82 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q71)
                                                 have q83 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q81 q82
                                                 have q87 := fun (q64 : ¬Tropic.Cmp q7 q8 q26 q3) => have q79 := (Tropic.X.D.small q7 true q26 true q3 q59 (Tropic.X.NF.atom q7 q3) q64 :); have q84 := (Tropic.X.D.plus _ _ _ _ _ _
                                                   (Tropic.X.D.negate _ _ _ _ _ q79 q80) (Tropic.X.D.good _ _ q26 _ _ _ q77 q78) q83 :); have q85 := (Tropic.Step.sign_zero _ _ q65 (Tropic.X.D.doneNeg _ _ _ _ _ q84 q73 q74) :);
                                                   (Tropic.Step.prod_nz q7 q24 q25 q26 rfl (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q46) q85 :)
                                                 have q88 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q47
                                                 have q89 := Tropic.Step.prod_nz q7 q22 q3 q27 rfl (Tropic.Step.cmp_z _ _ _ _ q41) q88
                                                 have q90 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q28 3 q22 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 10 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 11 q27 25 rfl rfl) (@Eq.refl
                                                   (Hy ℝ) q27) q89
                                                 have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q37) _ (Tropic.Mag.ofUnit _ _ q31 _ q90)
                                                 have q92 := Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q7 q28 q31 _ q40 _ (@Tropic.Mag.plus q7 q28 q31 _ q42 _ (Tropic.Mag.ofUnit _ _ q31 _ q48)))
                                                 have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q51 2) _ (@Tropic.Mag.times q7 q28 q31 _ (@Tropic.Mag.weak q7 q28 q31 q8 q24 _
                                                   (Tropic.spot_intro q7 q28 6 q24 25 rfl rfl) _ _ q49 (@Tropic.Step.cost_lb q7 q24) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q7 q31)) 2)
                                                 have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q97 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q66)
                                                 have q98 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q96 q97
                                                 have q99 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q25 q24) (Tropic.X.NF.atom q7 q25) (Tropic.X.NF.atom q7 q24) q98
                                                 have q100 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q25 q24)) (Tropic.Op.leSub q7 q25 q24) (@And.right _ _ (@Clock.g_trigger G c))
                                                 have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q102 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                                 have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q96 q101 q102
                                                 have q104 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q99 q100) q103
                                                 have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q66)
                                                 have q108 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q96 q107
                                                 have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q113 := fun (q95 : ¬Tropic.Cmp q7 q8 q25 q24) => have q106 := (Tropic.X.D.small q7 true q25 true q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q70)
                                                   (Tropic.X.NF.atom q7 q24) q95 :); have q109 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q106 q105) q104 q108 :); have q111 := (Tropic.X.D.doneNeg _ _ _ _ _ q109
                                                   (Tropic.X.NF.atom q7 q25) q110 :); have q112 := (Tropic.Step.sign_zero q7 q25 (Cash.NSARules.nat_nonneg c.g) q111 :); (Tropic.Step.cmp_z _ _ _ _ q46 q112 :)
                                                 have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 7 q25 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 6 q24 25 rfl rfl) (Classical.byContradiction q113)
                                                   (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q7 q31)
                                                 have q116 := Tropic.Step.prod_sign q7 q22 q3 q27 rfl false false (Cash.NSARules.nat_nonneg (Clock.q c)) (Cash.NSARules.nat_nonneg (Clock.t c))
                                                 have q117 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q26) (@Clock.t_trigger G c))
                                                 have q118 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q74 q80 q102
                                                 have q119 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q77 q117) q118
                                                 have q121 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q55)
                                                 have q124 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q74 q123
                                                 have q128 := fun (q115 : ¬Tropic.Cmp q7 q8 q3 q26) => have q120 := (Tropic.X.D.small q7 true q3 true q26 q72 q73 q115 :); have q122 := (Tropic.X.D.negate q7 true q3 q72 (@Cash.Proof.leaf
                                                   (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q71) q120 q121 :); have q125 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q122 q119 q124) (Tropic.X.NF.atom q7 q3) q81 :);
                                                   have q126 := (Tropic.Step.prod_sign q7 q22 q3 q27 rfl false true (Cash.NSARules.nat_nonneg (Clock.q c)) q125 :);
                                                   (Tropic.Step.prod_nz q7 q22 q3 q27 rfl (Tropic.Step.cmp_z _ _ _ _ q41) q88 (Tropic.Step.sign_zero _ _ q116 q126) :)
                                                 have q129 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 10 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 8 q26 25 rfl rfl) (Classical.byContradiction q128) q88
                                                   (Tropic.Mag.twoMark q7 q31)
                                                 have q137 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q3 q26)) (Tropic.Op.eqSub q7 q3 q26) (@Clock.t_trigger G c)
                                                 have q138 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q121 q75
                                                 have q140 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q61 q59
                                                 have q141 := Tropic.Op.aliasEq q7 q2 q27 (Cash.NSARules.nat_mul (Clock.q c) (Clock.t c))
                                                 have q142 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q60
                                                 have q143 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 (@Eq.refl Bool true)
                                                 have q144 := Tropic.X.NF.scale q7 q27 q2 q61 q61 0 1 0 0 (@Eq.refl Bool true) q141 q62 q143
                                                 have q145 := Tropic.X.NF.add q7 q2 q3 q4 q61 q59 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q61 q59) rfl q144 (Tropic.X.NF.atom q7 q3) q140
                                                 have q152 := fun (q1 : ¬Scale.Mod G q4) => have q134 := (fun (q63 : Tropic.Cmp q7 q8 q4 q27) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 5 q4 25 rfl rfl) _ _
                                                   (Tropic.spot_intro q7 q28 11 q27 25 rfl rfl) q63 (Tropic.Step.cmp_z q7 (Scale.v G) q4 q10 q1) (Tropic.Mag.twoMark q7 q31) :); have q130 := (Tropic.Mag.plus _ _ _ _ q94 _
                                                   (Tropic.Mag.plus _ _ _ _ q114 _ q129) :); have q131 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q93 _ q130) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q7 q28 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 25 rfl rfl) q1 q21 _ q131 (@Tropic.checked q7 q28 _ 25 rfl rfl) :); have q133 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q36 q44) q132 :); (Tropic.Mag.finish _ _ q133 :) :); have q135 := (Tropic.X.D.small q7 false q4 false q27 q61 q62 q134 :); have q147 := (fun
                                                   (q54 : ¬Tropic.Cmp q7 q8 q4 q26) => have q136 := (Tropic.X.D.small q7 false q4 false q26 q72 q73 q54 :); have q139 := (Tropic.X.D.plus _ _ _ _ _ _ q136
                                                   (Tropic.X.D.good _ _ q4 _ _ _ q77 q137) q138 :); have q146 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q135 q139 q140) q145 :); (Tropic.Step.cmp_z q7
                                                   (Scale.v G) q4 q10 q1 q146 :) :); have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 5 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 8 q26 25 rfl rfl)
                                                   (Classical.byContradiction q147) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q10 q1) (Tropic.Mag.twoMark q7 q31) :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q28 q31 _
                                                   (@Tropic.Mag.weak q7 q28 q31 q8 q24 _ (Tropic.spot_intro q7 q28 6 q24 25 rfl rfl) _ _ q49 (@Tropic.Step.cost_lb q7 q24) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q7 q31)) 2) _
                                                   (Tropic.Mag.plus _ _ _ _ q148 _ q114) :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 25 rfl rfl) q1 q21 _
                                                   (Tropic.Mag.plus _ _ _ _ q53 _ q149) (@Tropic.checked q7 q28 _ 25 rfl (@Eq.refl Bool true)) :); have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q44) q150 :);
                                                   (Tropic.Mag.finish _ _ q151 :)
                                                 exact Classical.byContradiction q152)

example : 1 ≺ₐ[c.d] (G.res c.M) := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (Hy ℝ) := hnatCast (Clock.M c)
                                       let q3 := Scale.res G q2
                                       let q4 : (Hy ℝ) := hnatCast (Clock.q c)
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 := Tropic.Step.one q7
                                       have q11 := fun (q9 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                       have q12 := @Iff.mp _ (¬Tropic.Cmp q7 (hnatCast (Clock.S c)) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                                       let q13 := Tropic.Step.two q7
                                       let q14 := Scale.R.val (Scale.res G q4)
                                       let q15 := q4 - q14
                                       let q16 := Tropic.Step.cost q7 q14
                                       let q17 := Scale.R.val q3
                                       let q18 := q2 - q17
                                       let q19 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q8) fun h => q16)) (Tropic.fork q7 4 (Tropic.fork q7 3
                                                                          (fun h => q14) fun h => Scale.v G) (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 (Scale.v G)) fun h => q4))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h =>
                                         Tropic.Step.cost q7 q4) (Tropic.fork q7 8 (fun h => q2) fun h => q17)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => hnatCast (Clock.S c)) fun h => Tropic.Step.cost q7 (hnatCast (Clock.S c)))
                                         (Tropic.fork q7 12 (fun h => q18) fun h => Tropic.Step.cost q7 q2))) }
                                       have q20 := Tropic.spot_intro q7 q19 5 (Tropic.Step.cost q7 (Scale.v G)) 9 rfl rfl
                                       have q21 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 (Scale.v G))
                                       have q22 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 4 (Scale.v G) 9 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q12) q21
                                       have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q7 _ q4 _ (@Tropic.Mag.rootMark q7 _))) _ q22
                                       have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 9 rfl rfl))) _ q23
                                       have q25 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                       have q26 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 9 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 9 4))))))) 9 rfl rfl
                                       have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 (Scale.v G) 9 rfl rfl) q25 q11 _ q24 q26
                                       have q28 := Tropic.spot_intro q7 q19 7 (Tropic.Step.cost q7 q4) 9 rfl rfl
                                       have q29 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q4 q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                       have q30 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q29) q21
                                       have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ q4 _ (@Tropic.spot_intro q7 q19 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q7 _ q4 _ (@Tropic.Mag.rootMark q7 _))) _ q30
                                       have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl))) _ q31
                                       have q35 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) q5 q11 _ q32 (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q33) :)
                                       have q36 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q35)
                                       have q37 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q15) (@Iff.refl _) q36
                                       have q39 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q15 _ (@Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) q4 _
                                         (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) (@Tropic.Op.subRow q7 q4 q14)))
                                       have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ _ _ q20 (@Tropic.Mag.rightMark q7 _ q2 _ (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q19 _ q13 _ _ (Tropic.spot_intro q7 q19 4
                                         (Scale.v G) 9 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.twoMark q7 _))
                                       have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl))) _ q48
                                       have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 (Scale.v G) 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                         (@Clock.M_trigger G c))) q11 _ q49 q26
                                       have q51 := Tropic.spot_intro q7 q19 13 (Tropic.Step.cost q7 q2) 9 rfl rfl
                                       have q52 := @Iff.mp _ (¬Tropic.Cmp q7 (hnatCast (Clock.S c)) q2 q8) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                       have q53 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q2 (Scale.v G))
                                       have q54 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_z _ _ _ _ q52) q53
                                       have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ q2 _ (@Tropic.spot_intro q7 q19 13 _ 9 rfl rfl) (@Tropic.Mag.leftMark q7 _ q2 _ (@Tropic.Mag.rootMark q7 _))) _ q54
                                       have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl))) _ q55
                                       have q59 := fun (q47 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) q47 q11 _ q56 (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q57) :)
                                       have q60 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q59)
                                       have q61 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q18) (@Iff.refl _) q60
                                       have q63 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl)
                                       have q64 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q63)
                                       have q65 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q51
                                       have q67 := Tropic.Mag.ofUnit _ _ (hnatCast (Clock.S c)) _ q63
                                       have q68 := Tropic.Mag.ofUnit _ _ (hnatCast (Clock.S c)) _ (Tropic.Mag.negUnit _ _ _ q63)
                                       have q69 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_z _ _ _ _ q52)
                                       have q71 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 13)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13)))))) 9 rfl rfl
                                       have q73 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q7 q2) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q7 (hnatCast (Clock.S c)))
                                       have q76 := fun (q66 : Tropic.Cmp q7 q13 (Tropic.Step.cost q7 q2) q8) => have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) q66 q69 (Tropic.Mag.twoMark q7
                                         (hnatCast (Clock.S c))) :); have q72 := (Tropic.Mag.forceMark _ _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q68 _ q70) q71 :); have q74 := (Tropic.Mag.plus _ _ _ _
                                         (Tropic.Mag.marked _ _ _ _ _ q51 q72) _ q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) q52 q11 _
                                         (Tropic.Mag.plus _ _ _ _ q67 _ q74) (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
                                       have q77 := Tropic.Mag.weak _ _ _ q13 _ _ q51 _ _ (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q69 (Tropic.Mag.twoMark q7 (Scale.v G))
                                       have q81 := fun (q46 : Tropic.Promo q7 true q2 q18) => have q62 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_z _ _ _ _ q52) :);
                                         have q78 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 12 q18 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46)
                                         (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q65) _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) :);
                                         have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q18 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) q61 q62 _ q79 (@Tropic.checked q7 q19 _ 9 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q80 :)
                                       have q82 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 12 q18 9 rfl rfl) q81
                                       have q87 := fun (q85 : Tropic.Good q7 true true q2) => have q86 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (Clock.M c)) q85 :); (Tropic.Step.cmp_z _ _ _ _ q52 q86 :)
                                       have q89 := fun (q44 : ¬Tropic.Promo q7 true q2 q17) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q17 9 rfl rfl) q44 :); have q83 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _
                                         (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 12 q18 9 rfl rfl) q17 _ (Tropic.spot_intro q7 q19 9 q17 9 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl)
                                         (@Tropic.Op.subRow q7 q2 q17))) _ q83 :); (Tropic.Lin.finish q7 q19 true q2 true (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))))) q84 0
                                                                                      (@Tropic.checked q7 q19 _ 9 rfl rfl) q87 :)
                                       have q90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89)
                                       have q91 := Tropic.Step.cmp_link _ q13 _ _ q90 (Tropic.Step.cmp_z _ _ _ _ q52)
                                       have q93 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q63)
                                       have q96 := fun (q94 : Tropic.Good q7 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q94)
                                       have q106 := fun (q103 : Tropic.Promo q7 true q4 q15) => have q104 := (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q103) (Tropic.Step.cmp_z _ _ _ _ q29) :);
                                         have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) q37 q104 _ (@Tropic.Mag.plus q7 q19 _ _
                                         (@Tropic.Mag.strong q7 q19 _ q13 q8 _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) q29 q11) _ (@Tropic.Mag.weak q7 q19 _ q13 q4 _
                                         (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q103) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q7 (Scale.v G))))
                                         (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :)
                                       have q107 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) q106
                                       have q112 := fun (q110 : Tropic.Good q7 true true q4) => have q111 := (Tropic.Step.sign_zero q7 q4 (trop_hnatCast (Clock.q c)) q110 :); (Tropic.Step.cmp_z _ _ _ _ q29 q111 :)
                                       have q114 := fun (q101 : ¬Tropic.Promo q7 true q4 q14) => have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) q101 :); have q108 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q4 _
                                         (@Tropic.Lin.radd q7 q19 q15 _ (@Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl)
                                         (@Tropic.Op.subRow q7 q4 q14))) _ q108 :); (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q109 0
                                                                                       (@Tropic.checked q7 q19 _ 9 rfl rfl) q112 :)
                                       have q115 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114)
                                       have q116 := Tropic.Step.cmp_link _ q13 _ _ q115 (Tropic.Step.cmp_z _ _ _ _ q29)
                                       have q117 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl) (Tropic.Step.cost_lb q7 q14) q116 (Tropic.Mag.rootMark q7 q13)
                                       have q118 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) q115 (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q7 q13)
                                       have q121 := fun (q92 : Tropic.Cmp q7 q13 q16 q8) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) q92 q96
                                         (Tropic.Mag.rootMark q7 q13) :); have q98 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q93 _ q97) (@Tropic.checked q7 q19 _ 9 rfl rfl) :);
                                         have q99 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl) q98 :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q63) _ q99 :);
                                         have q119 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q117 _ q118) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) q29 q11 _ q119 (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :)
                                       have q122 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (hnatCast (Clock.S c)) q4)
                                       have q123 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) (Tropic.Step.cost_ub _ _ q121) q96 q122
                                       have q124 := Tropic.Mag.plus _ _ _ _ q123 _ (@Tropic.Mag.marked q7 q19 _ q4 _ q28 (@Tropic.Mag.rightMark q7 _ _ q4 (@Tropic.Mag.rootMark q7 _)))
                                       have q130 := Tropic.spot_intro q7 q19 10 (hnatCast (Clock.S c)) 9 rfl rfl
                                       have q131 := Tropic.spot_intro q7 q19 11 (Tropic.Step.cost q7 (hnatCast (Clock.S c))) 9 rfl rfl
                                       have q132 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (hnatCast (Clock.S c)) q8) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                       have q133 := Tropic.Mag.weak _ _ _ q13 _ _ q130 _ _ q131 (Tropic.Step.cost_lb q7 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q132) q122
                                       have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ _ _ (@Tropic.spot_intro q7 q19 11 _ 9 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q4 (@Tropic.Mag.rootMark q7 _))) _ q133
                                       have q135 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ q63) _ q134
                                       have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _ q130 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q11 _ q135
                                         (@Tropic.checked q7 q19 _ 9 rfl rfl)
                                       have q142 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q114)
                                       have q146 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl)
                                       have q148 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                       have q150 := fun (q1 : ¬Much (Clock.d c) 1 q3) => have q42 := (fun (q41 : ¬Grow (Clock.d c) q3 1) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q43 := (@Iff.mp _ (Tropic.Cmp q7 q14 q17 q8)
                                         (@RTrop.grow G (Clock.d c) q3 1) (Classical.byContradiction q42) :); have q138 := (fun (q40 : Tropic.Cmp q7 q13 q14 q4) => have q125 := (Tropic.Mag.plus _ _ _ _ q124 _ (@Tropic.Mag.plus q7 q19 _ _
                                         (@Tropic.Mag.weak q7 q19 _ q13 q4 _ (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q29) q122) _ (@Tropic.Mag.weak q7 q19 _ q13 q14 _
                                         (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) q40 q116 q122)) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _
                                         (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl) _ q125 (@Tropic.checked q7 q19 _ 9 rfl rfl) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 9 q17 9 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) q43 q91 q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.weak q7 q19 _ q13 q2 _ (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) q17 _
                                         (Tropic.spot_intro q7 q19 9 q17 9 rfl rfl) q90 (Tropic.Step.cmp_z _ _ _ _ q52) q122) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q19 8 q2 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))) q11 _ q128 (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q129 q136) :) :); have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 6 q4 9 rfl rfl) q138 :); have q144 := (fun
                                         (q38 : ¬Tropic.Promo q7 false q14 q15) => have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) q38 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 9 6))) q139 (Tropic.Pack.spot (Nat.pow 9 0)) q140 :); (Tropic.Lin.finish q7 q19 true q14 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl)
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))))
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q141) 0 (@Tropic.checked q7 q19 _ 9 rfl rfl) q142 :) :);
                                         have q145 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q144) :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q146) _ (@Tropic.Mag.plus q7 q19 _ _
                                         (@Tropic.Mag.weak q7 q19 _ q13 q16 _ (Tropic.spot_intro q7 q19 2 q16 9 rfl rfl) q14 _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) (Tropic.Step.cost_ub _ _ q121) q96 (Tropic.Mag.twoMark q7
                                         (Scale.v G))) _ (@Tropic.Mag.weak q7 q19 _ q13 q14 _ (Tropic.spot_intro q7 q19 3 q14 9 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) q145 q116 (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
                                         have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q15 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q8 9 rfl rfl) q37 (Tropic.Step.cmp_link _ q13 _ _ q145 q116) _ q147 q148 :);
                                         (Tropic.Mag.finish _ _ q149 :)
                                       exact Classical.byContradiction q150)

theorem Clock.testable {A : Obj} [HFinite A] {n : ℕˢ}
    (h : hcard A ≤ 2^n) (w : (n:ℝˢ) ≼ (c.q:ℝˢ)^10) : Testable A := by
  have hp : (hcard A:ℝˢ) ≤ ((2^n:ℕˢ):ℝˢ) := hnatCast_le.mpr h
  have r : ((2^(c.q^10):ℕˢ):ℝˢ) ≤ horizonH := hnatCast_le.mpr c.room
  rw [testable_iff_card]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard A)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q10 := @congrArg _ Prop _ _ (fun _a => Grow 2 (hnatCast n) _a) (@hnatCast_pow ℝ Real.semiring (q c) 10)
   let q12 := Tropic.Step.two q5
   let q13 : (Hy ℝ) := hnatCast (2 ^ q c ^ 10)
   let q14 := Tropic.Step.cost q5 q13
   let q15 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 2 (fun h => horizonH) fun h => q13)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => q6) fun h => q2) (Tropic.fork q5 6 (fun h => hnatCast (2 ^ n)) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast (2 ^ n))) fun h => Tropic.Op.sub q5 q13 horizonH))) }
   have q16 := Tropic.spot_intro q5 q15 6 (hnatCast (2 ^ n)) 9 rfl rfl
   have q17 := Tropic.spot_intro q5 q15 7 (Tropic.Op.sub q5 q2 (hnatCast (2 ^ n))) 9 rfl rfl
   have q18 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (2 ^ n)))) (Tropic.Op.leSub q5 q2 (hnatCast (2 ^ n))) hp
   have q27 := Tropic.spot_intro q5 q15 1 (Tropic.Step.cost q5 horizonH) 9 rfl rfl
   have q28 := Tropic.Mag.marked _ _ _ _ _ q27 (Tropic.Mag.rootMark q5 horizonH)
   have q30 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) horizonH
   have q32 := fun (q29 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) q30 (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q29)
   have q33 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q15 2 horizonH 9 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q5 horizonH) q32 (Tropic.Mag.twoMark q5 horizonH)
   have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 4 q6 9 rfl rfl)
   have q36 := Tropic.Mag.ofUnit _ _ horizonH _ (Tropic.Mag.negUnit _ _ _ q35)
   have q39 := fun (q37 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
   have q49 := Tropic.spot_intro q5 q15 8 (Tropic.Op.sub q5 q13 horizonH) 9 rfl rfl
   have q50 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q13 horizonH)) (Tropic.Op.leSub q5 q13 horizonH) r
   have q64 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))))) 9 rfl rfl
   have q66 := fun (q1 : ¬Grow horizonH q2 1) => have q23 := (fun (q21 : Tropic.Good q5 true true q2) => have q22 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard A)) q21 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q22 :) :);
     have q25 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (hnatCast (2 ^ n))) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q11) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q19 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 9 5))
     (@Tropic.spot_intro q5 _ 5 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) q20 0 (@Tropic.checked q5 q15 _ 9 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25)
     (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q2 9 rfl rfl) _ _ q16 (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1)
     (Tropic.Mag.twoMark q5 horizonH) :); have q45 := (fun (q34 : Tropic.Cmp q5 q12 q14 q6) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q6 9 rfl rfl) q34 q39
     (Tropic.Mag.twoMark q5 horizonH) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q14 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q5 q15 _ 9 rfl rfl) :);
     have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 4 q6 9 rfl rfl) (two_mod _ _ (Eq.mpr (id q10) w)) q26 q41 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q6 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 5 q2 9 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Mag.weak _ _ _ q12 _ _
     (Tropic.spot_intro q5 q15 0 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q13 9 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q39 (Tropic.Mag.twoMark q5 horizonH) :); have q56 := (fun (q53 : Tropic.Good q5 true true q13) =>
     have q54 := (Tropic.Step.sign_zero q5 q13 (trop_hnatCast (2 ^ q c ^ 10)) q53 :); (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q45) q39 q54 :) :); have q58 := (fun (q47 : ¬Tropic.Cmp q5 q12 q13 horizonH) =>
     have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 horizonH 9 rfl rfl) q47 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q48 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q49 q50) :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q13 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 8 _ 9 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 2 horizonH 9 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 3 q13 9 rfl rfl) (@Tropic.Op.subRow q5 q13 _))) _ q51 :); (Tropic.Lin.finish q5 q15 true q13 true (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.spot_intro q5 q15 3 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q52 0 (@Tropic.checked q5 q15 _ 9 rfl rfl) q56 :) :); have q59 := (Tropic.Step.cmp_link _ q12 _ _
     (Tropic.Step.cost_ub _ _ q45) q39 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 horizonH 9 rfl rfl) (Classical.byContradiction q58) q59
     (Tropic.Mag.twoMark q5 horizonH) :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q33) _ (Tropic.Mag.plus _ _ _ _ q46 _ q60) :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q15 0 q14 9 rfl rfl) _ q61 (@Tropic.checked q5 q15 _ 9 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 4 q6 9 rfl rfl) (two_mod _ _ (Eq.mpr (id q10) w)) q26 q62 :);
     have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q2 9 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q63 _ q43) q64 :); (Tropic.Mag.finish _ _ q65 :)
   exact Classical.byContradiction q66)

theorem Clock.depth [c.Fast] (n : ℕˢ) (w : (n:ℝˢ) ≼ (c.t:ℝˢ)^2) :
    G.Mod ((2^n:ℕˢ):ℝˢ) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (2 ^ n)
   have q4 := @congrArg _ Prop _ _ (fun _a => Grow 2 (hnatCast n) _a) (@hnatCast_pow ℝ Real.semiring (t c) 2)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 : (Hy ℝ) := hnatCast (2 ^ t c ^ 2)
   let q10 := Tropic.Step.cost q6 q8
   have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => q8) fun h => q3) }) 1 q7 7 rfl rfl
   have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
   let q14 := Tropic.Step.two q6
   have q17 := fun (q15 : Tropic.Good q6 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q15)
   have q19 := Tropic.Mag.ofUnit q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => q8) fun h => q3) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q12
   have q24 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => q8) fun h => q3) }) 0 q10 7 rfl rfl
   have q25 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => q8) fun h => q3) }) 2 q8 7 rfl rfl
   have q29 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => q8) fun h => q3) }) 3 q3 7 rfl rfl
   have q31 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q7) (Tropic.fork q6 2 (fun h => q8) fun h => q3) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
   have q33 := fun (q1 : ¬Scale.Mod G q3) => have q9 := (Tropic.Step.cmp_link q6 q8 q3 q7 (two_mod _ _ (Eq.mpr (id q4) w)) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) :); have q23 := (fun (q13 : Tropic.Cmp q6 q14 q10 q7) =>
     have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl) _ _ q11 q13 q17 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q20 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q19 _ q18) (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q3 7 rfl rfl) _ _ q11 (two_mod _ _ (Eq.mpr (id q4) w)) (Tropic.Step.cmp_z q6
     (Scale.v G) q3 q7 q1) q20 :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q6 _ 3 q3 7 rfl rfl) q1 q9 _ q21 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :);
     have q26 := (Tropic.Mag.weak _ _ _ q14 _ _ q24 _ _ q25 (Tropic.Step.cost_ub _ _ q23) q17 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q6 _ _ _ q8 _ q25 q7 _ q11
     (@Fast.gossip G c qi1) (@Tropic.Step.cmp_link q6 q14 q10 q8 (Tropic.Step.cost_ub _ _ q23) q17) (@Tropic.Mag.rootMark q6 _)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 7 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q19 _ q27) (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q11 (two_mod _ _ (Eq.mpr (id q4) w)) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) q28 :);
     have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q29 q1 q9 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
   exact Classical.byContradiction q33)

end OAI.NumberTheory.EllipticRank.SAM
