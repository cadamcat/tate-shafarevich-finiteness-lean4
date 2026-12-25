-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Sweep
public import OAI.NumberTheory.EllipticRank.Dense.Path

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense.Runner
open NSA.Dense Growth

section Numeric
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Score normalization denominator. -/
def den (b n d : K) := (n-2)*(n-3)*(b+20*d)

private lemma faster {u v s t p q : K} (hs : 0 < s) (ht : 0 < t) (hp : 0 < p)
    (pos : 0 < u/s) (scale : t * p < s * q) (speed : q*u ≤ p*v) :
    u/s < v/t := by
  rw [div_lt_div_iff₀ hs ht]
  rw [div_pos_iff_of_pos_right hs] at pos
  rw [← mul_lt_mul_iff_right₀ hp]
  linarith only [mul_lt_mul_of_pos_right scale pos,mul_le_mul_of_nonneg_left speed hs.le]

private lemma cost_pos {b n d : K} (hb : 100 ≤ b) (hn : 100 ≤ n) (hd : 0 ≤ d) :
    0 < den b n d := by
  unfold den
  have : 0 < n-2 := by linarith
  have : 0 < n-3 := by linarith
  have : 0 < b := by linarith
  positivity

private lemma peel_num {b d u v : K} (hb : 100 ≤ b) (hd : 0 ≤ d) (db : 100*d ≤ b)
    (pos : 0 < u / den b b (d+1)) (speed : 4*u ≤ v) :
    u / den b b (d+1) < v / den b (b*2) d := by
  refine faster (cost_pos hb hb (by linarith)) (cost_pos hb (by linarith) hd) one_pos
    pos ?_ (q := 4) (by simpa)
  unfold den
  have : 0 ≤ (b-100)*b := mul_nonneg (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left db (show 0 ≤ b by linarith)]

private lemma shrink_num {b n d u v l : K} (hb : 100 ≤ b) (hd : 0 ≤ d)
    (bn : b ≤ n) (nl : n*n ≤ l)
    (pos : 0 < u / den b (n+1) d)
    (speed : (l-1) * ((n-2) * u) ≤ l*n*v) :
    u / den b (n+1) d < v / den b n d := by
  have ln : 0 < l*n := mul_pos (lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) nl)
    (by linarith)
  refine faster (cost_pos hb (by linarith) hd) (cost_pos hb (by linarith) hd) ln pos ?_
    (show ((l-1)*(n-2))*u ≤ _ by rw [mul_assoc]; exact speed)

  unfold den
  have p : 0 < 2*l-n*n+3*n-2 := by linarith [sq_nonneg n]
  rw [← sub_pos]
  convert! (mul_pos (mul_pos (show 0 < n-2 by linarith)
    (show 0 < b+20*d by linarith)) p) using 1
  ring

end Numeric

variable {R : Runner X Y} {k : ℕˢ}

def base (k : ℕˢ) : ℕˢ := 100*(k+1)
def width (k : ℕˢ) := base k * 2
def shots (k : ℕˢ) := width k * width k
abbrev Coins (k : ℕˢ) := Seeds (width k) (shots k)

/-- Depth `d`, shape parameter `n`, stack `F` of arrays of letters. -/
abbrev State := ℕˢ ×ᵢ (ℕˢ ×ᵢ (fixed Stack))

def Good (k : ℕˢ) (x : State) :=
  ifst x ≤ k ∧ base k ≤ ifst (isnd x) ∧ ifst (isnd x) ≤ width k

def budget (k d n : ℕˢ) : ℕˢ := d * width k + n

def steps (k : ℕˢ) : ℕˢ := budget k k (base k)

/-- Path library fits. -/
structure Ready (G : Scale) (k : ℕˢ) : Prop where
  mod : G.Mod k
  cost : Testable (HFin (steps k) ⟶ᵢ Coins k)

lemma size (h : Ready G k) :
    (100 : ℝˢ) ≤ base k ∧ G.Mod (base k) ∧ G.Mod (width k) ∧ G.Mod (shots k) ∧
      G.Mod (steps k) := by
  unfold shots steps budget width base
  push_cast
  have km := h.mod
  refine ⟨by linarith [show (0 : ℝˢ) ≤ k by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast k))) => q1 (trop_hnatCast k)
                                             exact Classical.byContradiction q2)], ?_⟩
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   let q3 : (Hy ℝ) := hnatCast k
   let q4 := 100 * (q3 + 1)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := q4 * 2
   let q7 := q6 * q6
   let q8 := q3 * q6
   let q9 := q8 + q4
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q17 := fun (q15 : Tropic.Good q12 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q15)
   let q19 := Tropic.Step.two q12
   have q20 := Tropic.Op.scaleMul q12 100 (q3 + 1) q4 1 100 rfl (Tropic.Op.castRow q12 100)
   let q21 : (Tropic.Basis q12) := { base := 1207, env := Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q13) fun h => q9) (Tropic.fork q12 2 (fun h => q6) fun h => q3)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q8)
     fun h => q7) (Tropic.fork q12 6 (fun h => q3 + 1) fun h => q4)) }
   have q22 := Tropic.spot_intro q12 q21 6 (q3 + 1) 1207 rfl rfl
   have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) _ _ q22 _ _ q20
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 _ _ (@Tropic.Lin.radd q12 _ q3 _ (@Tropic.spot_intro q12 _ 3 q3 1207 rfl rfl) q13 _ (@Tropic.spot_intro q12 _ 0 q13 1207 rfl rfl) _ _
     (@Tropic.spot_intro q12 _ 6 _ 1207 rfl rfl) rfl) 100) _ (Tropic.Lin.rzNeg _ _ _ q23)
   have q27 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q3 _ (@Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _ q22 rfl)) 100
   have q28 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q23)
   have q29 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) (trop_hnatCast k)
   have q30 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1207 3)) q29 100
   have q34 := fun (q26 : ¬Tropic.Promo q12 true q13 q4) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) q26 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1207 7))) q31 :); (Tropic.Lin.finish q12 q21 true q13 true (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6))))) 100) (Tropic.Pack.plus
                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 6)) 100)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 1207 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 7))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 99 (@Tropic.checked q12 q21 _ 1207 rfl rfl) (Tropic.Step.pos_one q12) :)
   have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
   have q44 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q34)
   have q51 := fun (q14 : ¬Tropic.Cmp q12 (Scale.v G) q4 q13) => have q38 := (fun (q25 : Tropic.Cmp q12 q19 q4 q13) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) q25 (Tropic.Step.cmp_link _ q19 _ _ q35 q17) (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) q14 q17 _ q36 (@Tropic.checked q12 q21 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) q38 :); have q40 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) q39 100 :); have q46 := (fun (q18 : ¬Tropic.Cmp q12 q19 q4 q3) =>
     have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q18 :); have q42 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) q41 100 :);
     have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q24) _ (Tropic.Lin.plus _ _ _ _ _ q40 _ q42) :); (Tropic.Lin.finish q12 q21 true q4 true (Tropic.Pack.spot (Nat.pow 1207 7))
     (@Tropic.spot_intro q12 _ 7 q4 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1207 6)))) 100) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 6)) 100)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) 100) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) 100))) q43 0 (@Tropic.checked q12 q21 _ 1207 rfl rfl) q44 :) :);
     have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) (Tropic.Step.cmp_link _ q19 _ _ q35 q17) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) km q47 (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl)
     (Classical.byContradiction q46) (Tropic.Step.cmp_link _ q19 _ _ q35 q17) (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 0 q13 1207 rfl rfl) _ _
     (@Tropic.spot_intro q12 _ 7 q4 1207 rfl rfl) q14 q17 _ (Tropic.Mag.plus _ _ _ _ q48 _ q49) (@Tropic.checked q12 q21 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
   have q54 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q12 q4 2 q6 rfl) (Tropic.Op.castRow q12 2)
   have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) _ _ q54
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q21 _ (Tropic.Lin.rzNeg _ _ _ q23) 2) _ (Tropic.Lin.rzNeg _ _ _ q55)
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.radd q12 q21 q3 _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _ q22 rfl) 200) _ q56
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q3 _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q13 _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _ q22 rfl)) 200) _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzTimes q12 q21 _ q23 2) _ q55)
   have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1207 3)) q29 200
   have q66 := fun (q59 : ¬Tropic.Promo q12 true q13 q6) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) q59 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1207 2))) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q60) _ q63 :);
     (Tropic.Lin.finish q12 q21 true q13 true (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6))))) 200) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 1207 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 6)) 100))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 1207 7)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 3)) 200) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 2))))) q64 199 (@Tropic.checked q12 q21 _ 1207 rfl rfl)
        (Tropic.Step.pos_one q12) :)
   have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
   have q76 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q66)
   have q83 := fun (q52 : ¬Tropic.Cmp q12 (Scale.v G) q6 q13) => have q70 := (fun (q58 : Tropic.Cmp q12 q19 q6 q13) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) q58 (Tropic.Step.cmp_link _ q19 _ _ q67 q17) (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) q52 q17 _ q68 (@Tropic.checked q12 q21 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) q70 :); have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) q71 200 :); have q78 := (fun (q53 : ¬Tropic.Cmp q12 q19 q6 q3) =>
     have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q53 :); have q74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) q73 200 :);
     have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q57) _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q74) :); (Tropic.Lin.finish q12 q21 true q6 true (Tropic.Pack.spot (Nat.pow 1207 2))
     (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1207 6)))) 200) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1207 6)) 100)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 7)) 2)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) 200) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) 200))) q75 0 (@Tropic.checked q12 q21 _ 1207 rfl rfl) q76 :) :);
     have q79 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) (Tropic.Step.cmp_link _ q19 _ _ q67 q17) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) km q79 (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl)
     (Classical.byContradiction q78) (Tropic.Step.cmp_link _ q19 _ _ q67 q17) (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) q52 q17 _ (Tropic.Mag.plus _ _ _ _ q80 _ q81) (@Tropic.checked q12 q21 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
   have q85 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl)
   have q86 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q85)
   have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q21 _ _ (@Tropic.Mag.weak q12 q21 _ _ q6 _ (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) (Classical.byContradiction q83)
     (Tropic.Step.cmp_link _ q19 _ _ q67 q17) (Tropic.Mag.rootMark q12 (Scale.v G))) 2) _ (@Tropic.Mag.ofUnit q12 q21 _ _ (@Tropic.Mag.ofMul q12 q21 q6 _ (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) q6 _
     (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) q7 _ (Tropic.spot_intro q12 q21 5 q7 1207 rfl rfl) rfl (@Tropic.Step.prod_nz q12 q6 q6 q7 rfl (Tropic.Step.cmp_link _ q19 _ _ q67 q17) (Tropic.Step.cmp_link _ q19 _ _ q67 q17))))
   have q89 := fun (q84 : ¬Tropic.Cmp q12 (Scale.v G) q7 q13) => have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 5 q7 1207 rfl rfl) q84 q17 _
     (Tropic.Mag.plus _ _ _ _ q86 _ q87) (@Tropic.checked q12 q21 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
   have q95 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q12 q21 _ (@Tropic.Lin.rzTimes q12 q21 _ (@Tropic.Lin.radd q12 q21 q3 _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q13 _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _ q22 rfl) 100) _ (@Tropic.Lin.rzPlus q12 q21 _ (Tropic.Lin.rzNeg _ _ _ q23) _ (@Tropic.Lin.radd q12 q21 q8 _ (Tropic.spot_intro q12 q21 4 q8 1207 rfl rfl) q4 _
     (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) q9 _ (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) rfl)))
   have q98 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q12 q21 _ q23 _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q8 _ (Tropic.spot_intro q12 q21 4 q8 1207 rfl rfl) q4 _
     (Tropic.spot_intro q12 q21 7 q4 1207 rfl rfl) q9 _ (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) rfl)))
   have q99 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q98) _ q30
   have q102 := fun (q100 : ¬Tropic.Good q12 true false q6) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q66) (Tropic.Step.sign_cover _ _ q100)
   have q103 := Tropic.Step.prod_sign q12 q3 q6 q8 rfl false false (trop_hnatCast k) (Classical.byContradiction q102)
   have q104 := Tropic.Lin.ofGood _ _ _ q13 false _ _ (Tropic.spot_intro q12 q21 4 q8 1207 rfl rfl) q103
   have q108 := fun (q97 : ¬Tropic.Promo q12 true q13 q9) => have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) q97 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 1207 4)) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 1))) q105 :); (Tropic.Lin.finish q12 q21 true q13 true (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3))
                                                                                               (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6))))) 100) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 6)) 100)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 4)) (Tropic.Pack.spot (Nat.pow 1207 7))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 1207 1))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 3)) 100)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 1207 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 1))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q106) 99
                                                                                               (@Tropic.checked q12 q21 _ 1207 rfl rfl) (Tropic.Step.pos_one q12) :)
   have q109 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108)
   have q123 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q108)
   have q136 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1207 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 3))
     (Tropic.Pack.spot (Nat.pow 1207 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 1)))))))) 1207 rfl rfl
   have q138 := fun (q1 : ¬(Scale.Mod G q4 ∧ Scale.Mod G q6 ∧ Scale.Mod G q7 ∧ Scale.Mod G q9)) => have q93 := (fun (q10 : Tropic.Cmp q12 (Scale.v G) q9 q13) => have q90 := (@And.intro (Scale.Mod G q7) (Scale.Mod G q9)
     (Classical.byContradiction q89) q10 :); have q91 := (@And.intro (Scale.Mod G q6) _ (Classical.byContradiction q83) q90 :); have q92 := (@And.intro (Scale.Mod G q4) _ (Classical.byContradiction q51) q91 :); (q1 q92 :) :);
     have q112 := (fun (q96 : Tropic.Cmp q12 q19 q9 q13) => have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) q96
     (Tropic.Step.cmp_link _ q19 _ _ q109 q17) (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) q93 q17 _ q110 (@Tropic.checked q12 q21 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) q112 :); have q114 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) q113 100 :); have q117 := (fun (q115 : Tropic.Cmp q12 q19 q9 q3) =>
     have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) q93 q17 _ (@Tropic.Mag.plus q12 q21 _ _ (@Tropic.Mag.weak q12 q21 _ _ q3 _
     (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) km (@Tropic.Step.cmp_link q12 q19 q9 q3 q115 (Tropic.Step.cmp_link _ q19 _ _ q109 q17)) (Tropic.Mag.rootMark q12 (Scale.v G))) _
     (@Tropic.Mag.weak q12 q21 _ q19 q9 _ (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) q3 _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q115 (Tropic.Step.cmp_link _ q19 _ _ q109 q17) (Tropic.Mag.twoMark q12 (Scale.v G))))
     (@Tropic.checked q12 q21 _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) q117 :); have q119 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) q118 100 :); have q125 := (fun (q94 : ¬Tropic.Cmp q12 q19 q9 q8) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q21 4 q8 1207 rfl rfl) q94 :);
     have q121 := (Tropic.Lin.plus _ _ _ _ _ q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 4))) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q114) _ q121 :);
     (Tropic.Lin.finish q12 q21 true q9 true (Tropic.Pack.spot (Nat.pow 1207 1)) (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1207 3)) (Tropic.Pack.spot (Nat.pow 1207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 6)))) 100) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1207 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1207 6)) 100)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 4)) (Tropic.Pack.spot (Nat.pow 1207 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1207 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0))) 100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 3))) 100) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1207 4))))) q122 0 (@Tropic.checked q12 q21 _ 1207 rfl rfl) q123 :) :); have q126 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125) (Tropic.Step.cmp_link _ q19 _ _ q109 q17) :);
     have q127 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 4 q8 1207 rfl rfl) rfl q126 :); have q130 := (fun
     (q128 : Tropic.Good q12 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125) (Tropic.Step.cmp_link _ q19 _ _ q109 q17) (Tropic.Step.prod_left q12 q3 q6 q8 rfl q128) :);
     have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 3 q3 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) km q130 (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 4 q8 1207 rfl rfl) (Classical.byContradiction q125) (Tropic.Step.cmp_link _ q19 _ _ q109 q17) (Tropic.Mag.twoMark q12 (Scale.v G)) :);
     have q133 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q127 :); have q134 := (Tropic.Mag.plus _ _ _ _ q131 _ q132 :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q21 _ _ q86 _ (@Tropic.Mag.weak q12 q21 _ _ q6 _
     (Tropic.spot_intro q12 q21 2 q6 1207 rfl rfl) q13 _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) (Classical.byContradiction q83) (Tropic.Step.cmp_link _ q19 _ _ q67 q17) (Tropic.Mag.rootMark q12 (Scale.v G)))) _
     (Tropic.Mag.plus _ _ _ _ q133 _ q134) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q13 1207 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q9 1207 rfl rfl) q93 q17 _ q135 q136 :);
     (Tropic.Mag.finish _ _ q137 :)
   exact Classical.byContradiction q138)

lemma coins_nonempty (k) : Nonempty (Coins k) := by
  (suffices q0 : ∀ (k : ℕ), Nonempty (Fin (Nat.cast 100 * (k + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (k + 1) * Nat.cast 2 * (Nat.cast 100 * (k + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (k + 1) * Nat.cast 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
      have q18 := @instMulHy._proof_1 ℕ instMulNat (width k) (width k)
      have q31 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 100)) :); have q29 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
        (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i =>
        q2 i + 1) q6 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i =>
        Nat.cast 100 * (q2 i + 1)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q12 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (width k) _ (fun i => Nat.cast 100 * (q2 i + 1) * Nat.cast 2)
        (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (width k)) _ (fun i => Fin
        (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q1) q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ q18 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q15 q14) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (shots k) _ (fun i => Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q1) q19 :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (shots k)) _ (fun i => Fin
        (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2))) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (width k)) _
        (fun i => Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) q22 q16 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (ProdObj (HFin (shots k)) (HFin (width k))) _ (fun i => Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) q17 q24 :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q28 := (Transfer.finish _ _ (Transfer.tr_nonempty (Coins k) _ q26) (fun (q27 : ShelfModel.Sample) => q0 (q2 q27)) :);
        (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
      exact Transfer.doneClose _ _ q31); clear k; intro k)
  push_cast
  exact ⟨fun _ => (⟨0, by positivity⟩,⟨0, by positivity⟩)⟩

lemma bounded (h : Ready G k) {x} (hx : Good k x) :
    G.Mod ((ifst x : ℕˢ)) ∧ G.Mod ((ifst (isnd x) : ℕˢ)) := by
  have : ((ifst x : ℕˢ) : ℝˢ) ≤ k := hnatCast_le.mpr hx.1
  have : ((ifst (isnd x) : ℕˢ) : ℝˢ) ≤ width k := hnatCast_le.mpr hx.2.2
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (ifst x)
   let q3 : (Hy ℝ) := hnatCast (ifst (isnd x))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q11 := fun (q9 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   let q13 := Tropic.Step.two q6
   let q14 : (Hy ℝ) := hnatCast (width k)
   let q15 := Tropic.Op.sub q6 q2 (hnatCast k)
   let q16 := Tropic.Op.sub q6 q3 q14
   let q17 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => q14)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q15) fun h => hnatCast k) (Tropic.fork q6 5
     (fun h => q2) fun h => q16)) }
   have q18 := Tropic.spot_intro q6 q17 4 (hnatCast k) 7 rfl rfl
   have q19 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q2 (hnatCast k)) qi1
   have q20 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q17 3 q15 7 rfl rfl) q19
   have q32 := fun (q8 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q25 := (fun (q23 : Tropic.Good q6 true true q2) => have q24 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (ifst x)) q23 :); (Tropic.Step.cmp_z _ _ _ _ q8 q24 :) :);
     have q27 := (fun (q12 : ¬Tropic.Cmp q6 q13 q2 (hnatCast k)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q12) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q2 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q6 _ 5 q2 7 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q21 :); (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 7 5)) (@Tropic.spot_intro q6 _ 5 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))))) q22 0 (@Tropic.checked q6 q17 _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q8) :);
     have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q17 0 q7 7 rfl rfl) (Ready.mod h) q28 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 5 q2 7 rfl rfl) _ _ q18 (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 q2 7 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) (@Tropic.checked q6 q17 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :)
   have q35 := And.left (@And.right _ _ (@And.right _ _ (@size G k h)))
   have q38 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q3 q14) this
   have q39 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q17 6 q16 7 rfl rfl) q38
   have q50 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q52 := fun (q1 : ¬(Scale.Mod G q2 ∧ Scale.Mod G q3)) => have q34 := (fun (q4 : Tropic.Cmp q6 (Scale.v G) q3 q7) => have q33 := (@And.intro (Scale.Mod G q2) (Scale.Mod G q3) (Classical.byContradiction q32) q4 :); (q1 q33 :) :);
     have q44 := (fun (q42 : Tropic.Good q6 true true q3) => have q43 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (ifst (isnd x))) q42 :); (Tropic.Step.cmp_z _ _ _ _ q34 q43 :) :); have q46 := (fun (q36 : ¬Tropic.Cmp q6 q13 q3 q14) =>
     have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 2 q14 7 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus q6 q17 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q37 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 6))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q3 _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 6 q16 7 rfl rfl) q14 _
     (Tropic.spot_intro q6 q17 2 q14 7 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q40 :); (Tropic.Lin.finish q6 q17 true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
     (Tropic.spot_intro q6 q17 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 6))))) q41 0 (@Tropic.checked q6 q17 _ 7 rfl rfl) q44 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46)
     (Tropic.Step.cmp_z _ _ _ _ q34) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q7 7 rfl rfl) q35 q47 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
     have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q14 7 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
     have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q3 7 rfl rfl) q34 q11 _ (Tropic.Mag.plus _ _ _ _ q48 _ q49) q50 :); (Tropic.Mag.finish _ _ q51 :)
   exact Classical.byContradiction q52)

lemma den_pos (h : Ready G k) {x} (hx : Good k x) :
    0 < den (G.res (base k)) (G.res ((ifst (isnd x) : ℕˢ))) (G.res ((ifst x : ℕˢ))) := by
  have : (base k : ℝˢ) ≤ (ifst (isnd x) : ℕˢ) := hnatCast_le.mpr hx.2.1
  exact cost_pos (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                      let q3 : (Scale.R G) := 100
                      let q4 : (Hy ℝ) := hnatCast (base k)
                      let q5 := Scale.res G q4
                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                      let q8 := Scale.R.val q5
                      let q9 := Tropic.Op.sub q7 100 q8
                      let q10 := Tropic.Op.sub q7 100 q4
                      let q11 := q4 - q8
                      let q12 := Tropic.Step.one q7
                      let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q8) fun h => 100)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q10) fun h => q4)
                        (Tropic.fork q7 5 (fun h => q11) fun h => q12)) }
                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 100 13 rfl rfl) (Tropic.Op.subRow q7 100 q8)
                      have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 100 13 rfl rfl) (Tropic.Op.subRow q7 100 q4)
                      have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q4 13 rfl rfl) (Tropic.Op.subRow q7 q4 q8)
                      have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                      have q18 := @Iff.mp _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 100 q4) (@And.left _ _ (@size G k h))
                      have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q13 3 q10 13 rfl rfl) q18
                      have q21 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@And.left _ _ (@And.right _ _ (@size G k h)))
                      have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q11) (@Iff.refl _) q21
                      have q46 := fun (q1 : ¬q3 ≤ q5) => have q25 := (fun (q23 : Tropic.Good q7 false false q9) => have q24 := (@Iff.mpr (Scale.R.val q3 ≤ q8) (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 100 q8)
                        (Tropic.Step.of_zero _ _ true q23) :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q24) :) :); have q31 := (fun (q28 : Scale.R.val q3 = q8) => have q29 := (@Iff.mp (Scale.R.val q3 = q8) (Tropic.Good q7 false false q9)
                        (Tropic.Op.eqSub q7 100 q8) q28 :); have q30 := (@Iff.mpr (Scale.R.val q3 ≤ q8) (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 100 q8) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr
                        (@RTrop.le G q3 q5) q30) :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q27 : ¬Tropic.Cmp q7 (Scale.v G) q12 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
                        (Scale.R.val q3 - q8)) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl)
                        (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q38 := (fun (q20 : Tropic.Promo q7 true q9 q11) => have q26 := (Tropic.Step.cmp_link _
                        (Tropic.Step.two q7) _ _ (Tropic.Step.promo_cmp _ _ _ _ q20) q25 :); have q36 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _
                        (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q20) q25 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) _ _
                        (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) q22 q26 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q7 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :);
                        have q39 := (Tropic.Lin.ofNotPromo q7 q13 q9 true q11 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 13 3))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q17) _ q40 :); have q44 := (fun
                        (q42 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q7 100 q8) q42)) :);
                        (Tropic.Lin.finish q7 q13 true q9 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                           (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q41 0
                           (@Tropic.checked q7 q13 _ 13 rfl rfl) q44 :)
                      exact Classical.byContradiction q46)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                                 let q3 : (Scale.R G) := 100
                                                                 let q4 : (Hy ℝ) := hnatCast (ifst (isnd x))
                                                                 let q5 := Scale.res G q4
                                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                 let q8 : (NSA.Obj.El (fixed ℝ)) := 100
                                                                 let q9 := Scale.R.val q5
                                                                 let q10 := Tropic.Op.sub q7 q8 q9
                                                                 let q11 : (Hy ℝ) := hnatCast (base k)
                                                                 let q12 := Tropic.Op.sub q7 q8 q11
                                                                 let q13 := Tropic.Op.sub q7 q11 q4
                                                                 let q14 := q4 - q9
                                                                 let q15 := Tropic.Step.one q7
                                                                 let q16 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q8) fun h =>
                                                                                                    q12)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q11) fun h => q13) (Tropic.fork q7 6 (fun h => q4) (Tropic.fork q7 7 (fun h => q14)
                                                                   fun h => q15))) }
                                                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 0 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q8 17 rfl rfl)
                                                                   (Tropic.Op.subRow q7 q8 q9)
                                                                 have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 3 q12 17 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q8 17 rfl rfl)
                                                                   (Tropic.Op.subRow q7 q8 q11)
                                                                 have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                                                 have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.radd q7 q16 q13 _ (@Tropic.spot_intro q7 q16 5 q13 17 rfl rfl) q4 _
                                                                   (@Tropic.spot_intro q7 q16 6 q4 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 4 q11 17 rfl rfl) (@Tropic.Op.subRow q7 q11 q4)) _ (@Tropic.Lin.radd q7 q16 q14 _
                                                                   (@Tropic.spot_intro q7 q16 7 q14 17 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 1 q9 17 rfl rfl) q4 _ (@Tropic.spot_intro q7 q16 6 q4 17 rfl rfl) (@Tropic.Op.subRow q7 q4 q9)))
                                                                 have q21 := @Iff.mp _ (Tropic.Good q7 true true q12) (Tropic.Op.leSub q7 q8 q11) (@And.left _ _ (@size G k h))
                                                                 have q22 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q16 3 q12 17 rfl rfl) q21
                                                                 have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q22
                                                                 have q24 := @Iff.mp _ (Tropic.Good q7 true true q13) (Tropic.Op.leSub q7 q11 q4) this
                                                                 have q25 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q16 5 q13 17 rfl rfl) q24
                                                                 have q27 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q15 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@And.right _ _ (@bounded G k h x hx)))
                                                                 have q50 := fun (q1 : ¬q3 ≤ q5) => have q30 := (fun (q28 : Tropic.Good q7 false false q10) => have q29 := (@Iff.mpr (Scale.R.val q3 ≤ q9) (Tropic.Good q7 true true q10)
                                                                   (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q28) :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q29) :) :); have q36 := (fun (q33 : Scale.R.val q3 = q9) =>
                                                                   have q34 := (@Iff.mp (Scale.R.val q3 = q9) (Tropic.Good q7 false false q10) (Tropic.Op.eqSub q7 q8 q9) q33 :); have q35 := (@Iff.mpr (Scale.R.val q3 ≤ q9)
                                                                   (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q34) :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q35) :) :);
                                                                   have q37 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q36) :); have q39 := (fun (q32 : ¬Tropic.Cmp q7 (Scale.v G) q15 q10) => @Iff.mp _ (¬¬Grow
                                                                   (Scale.v G) 1 (Scale.R.val q3 - q9)) (@Iff.refl _) q37 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                   (Tropic.spot_intro q7 q16 8 q15 17 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q10 17 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q27)
                                                                   (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q43 := (fun (q26 : Tropic.Promo q7 true q10 q14) => have q31 := (Tropic.Step.cmp_link _ (Tropic.Step.two q7) _ _
                                                                   (Tropic.Step.promo_cmp _ _ _ _ q26) q30 :); have q41 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ (Tropic.spot_intro q7 q16 0 q10 17 rfl rfl) _ _
                                                                   (Tropic.spot_intro q7 q16 7 q14 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q26) q30 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q7 q16 7 q14 17 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 q15 17 rfl rfl) q27 q31 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41)
                                                                   (@Tropic.checked q7 q16 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofNotPromo q7 q16 q10 true q14 (Tropic.Pack.spot (Nat.pow 17 7))
                                                                   (Tropic.spot_intro q7 q16 7 q14 17 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus q7 q16 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q25 (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 17 7))) q44 :); have q48 := (fun (q46 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q5) (@Iff.mpr _ _
                                                                   (Tropic.Op.leSub q7 q8 q9) q46)) :); (Tropic.Lin.finish q7 q16 true q10 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q45) 0 (@Tropic.checked q7 q16 _ 17 rfl rfl) q48 :)
                                                                 exact Classical.byContradiction q50))
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := Scale.res G (hnatCast (ifst x))
         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
         let q5 := Tropic.Step.one q4
         let q6 := Scale.R.val q2
         let q7 := hnatCast (ifst x) - q6
         have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q7) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@And.left _ _ (@bounded G k h x hx)))
         let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
         let q11 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q5) fun h => q10)) (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h => hnatCast (ifst x))
           fun h => Tropic.Step.zero q4)) }
         have q12 := Tropic.spot_intro q4 q11 4 (hnatCast (ifst x)) 9 rfl rfl
         have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) _ _ q12 (Tropic.Op.subRow q4 (hnatCast (ifst x)) q6)
         have q14 := Tropic.Lin.ofGood _ _ true q6 false _ _ q12 (trop_hnatCast (ifst x))
         let q26 := Tropic.Step.two q4
         have q38 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) _ _
           (@Tropic.spot_intro q4 q11 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q6)))
         have q39 := Tropic.spot_intro q4 q11 5 (Tropic.Step.zero q4) 9 rfl rfl
         have q47 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
         have q49 := fun (q1 : ¬0 ≤ q2) => have q19 := (fun (q18 : Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q18) :); have q21 := (fun (q9 : ¬Tropic.Promo q4 true q6 q7) =>
           have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) q9 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q15 :);
           have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q13) _ q16 :); (Tropic.Lin.finish q4 q11 true q6 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q4 _ 3 q6 9 rfl rfl) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 9 0))))) q17 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) q19 :) :); have q22 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q21) :); have q25 := (fun (q23 : Tropic.Good q4 false false q6) =>
           have q24 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q4 q6 false q23) :); (q1 q24 :) :); have q31 := (fun (q28 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) =>
           have q29 := (Tropic.Step.of_zero q4 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q6) q28) :); have q30 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) q29 :); (q1 q30 :) :); have q32 := (Tropic.Op.impApp _ _
           (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q27 : ¬Tropic.Cmp q4 (Scale.v G) q5 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q10) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
           have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rootMark q4
           (Scale.v G)) :); have q36 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) q22 q25 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
           have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q44 := (fun (q37 : ¬Tropic.Cmp q4 q26 q10 q6) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _
           (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl) q37 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q39 rfl) (Tropic.Pack.spot
           (Nat.pow 9 3)) q40 :); (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3))))
           (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) q42 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q6 9 rfl rfl)
           (Classical.byContradiction q44) q42 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q36 _ q45) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q4 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 9 rfl rfl) q8 (Tropic.Step.cmp_link _ q26 _ _ q22 q25) _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
         exact Classical.byContradiction q49))

/-- Normalized total score. -/
def merit (R : Runner X Y) (h : Ready G k) (x : State) (hx : Good k x) :=
  R.total ((ifst x : ℕˢ)) ((ifst (isnd x) : ℕˢ)) (bounded h hx).2 (isnd (isnd x)) /
    den (G.res (base k)) (G.res ((ifst (isnd x) : ℕˢ))) (G.res ((ifst x : ℕˢ)))

lemma legal_merit (R : Runner X Y) (h : Ready G k) : Legal (R.merit h) := by
  unfold merit; simp only [div_eq_mul_inv]
  change Legal (fun x hx =>
    R.total (ifst x) (ifst (isnd x)) (bounded h hx).2 (isnd (isnd x)) *
    Scale.invNZ (den (G.res (base k)) (G.res' _ (bounded h hx).2)
      (G.res' _ (bounded h hx).1)) (den_pos h hx).ne')
  unfold den
  (set_option backward.isDefEq.respectTransparency false in
   let q5 := ProdObj (fixed ℕ) (fixed Stack)
   let q6 := ProdObj (fixed ℕ) q5
   have q14 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
   let q15 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)
   let q45 := Scale.res G (hnatCast (base k))
   have q63 := @bounded _ _ h
   have q64 := @LT.lt.ne' (Scale.R G) instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder
   have q65 := @den_pos _ _ h
   exact fun (q1 : Probe) => have q67 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q6) (q7 : Plot q4) => have q62 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj))
     (q10 : ∀ (j : NSA.Obj.El q8.obj), Good k (q4 (ieval q9 j))) (q11 : Plot q10) => have q13 := (fun (q12 : NSA.Obj.El q8.obj) => @ifst._proof_1 (fixed ℕ) q5 (q4 (ieval q9 q12)) :); have q16 := (@legal_auto _ _ _ q14 (Transfer.Prog.push
     ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) q15 q5) q8 :); have q17 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q8) (plot_id q8) :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q16
     (Plot.app (Plot.asLegal q7 q8) q17) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_total G κ C X Y R q8) (fun i => ifst (q4 (ieval q9 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q18) :); have q22 := (fun
     (q20 : NSA.Obj.El q8.obj) => @ifst._proof_1 (fixed ℕ) (fixed Stack) (isnd (q4 (ieval q9 q20))) :); have q23 := (@legal_auto _ _ _ q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) q15
     (fixed Stack)) q8 :); have q25 := (fun (q24 : NSA.Obj.El q8.obj) => @isnd._proof_1 (fixed ℕ) q5 (q4 (ieval q9 q24)) :); have q26 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (q4 (ieval q9 i))) q23
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q18) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun i => ifst (isnd (q4 (ieval q9 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q26) :); have q29 := (fun (q28 : NSA.Obj.El q8.obj) =>
     And.right (bounded h (q10 q28)) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q27 q29 (@plot_proof q8 _ q29) :); have q33 := (fun (q31 : NSA.Obj.El q8.obj) => @isnd._proof_1 (fixed ℕ) (fixed Stack) (isnd (q4 (ieval q9 q31))) :);
     have q34 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun i => isnd (isnd (q4 (ieval q9 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q26) :); have q37 := (fun (q35 : NSA.Obj.El q8.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (ifst (isnd (q4
     (ieval q9 q35)))) :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q8 :); have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => ifst (isnd (q4 (ieval q9 i)))) q38
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q26) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' G q8) (fun i => hnatCast (ifst (isnd (q4 (ieval q9 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q39) :);
     have q41 := (@Plot.app _ _ _ _ _ _ _ _ q40 q29 (@plot_proof q8 _ q29) :); have q42 := (Plot.app (Plot.app (@Scale.legal_sub G q8) q41) (@legal_auto _ _ _ (Scale.instAllLegalR G) 2 q8) :); have q43 := (Plot.app (Plot.app
     (@Scale.legal_sub G q8) q41) (@legal_auto _ _ _ (Scale.instAllLegalR G) 3 q8) :); have q44 := (Plot.app (Plot.app (@Scale.legal_mul G q8) q42) q43 :); have q46 := (Plot.app (@Scale.legal_add G q8) (@legal_auto _ _ _
     (Scale.instAllLegalR G) q45 q8) :); have q47 := (Plot.app (@Scale.legal_mul G q8) (@legal_auto _ _ _ (Scale.instAllLegalR G) 20 q8) :); have q50 := (fun (q48 : NSA.Obj.El q8.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (ifst (q4
     (ieval q9 q48))) :); have q51 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => ifst (q4 (ieval q9 i))) q38 (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q18) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' G q8)
     (fun i => hnatCast (ifst (q4 (ieval q9 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q51) :); have q54 := (fun (q53 : NSA.Obj.El q8.obj) => And.left (bounded h (q10 q53)) :); have q55 := (@Plot.app _ _ _ _ _ _ _ _ q52 q54
     (@plot_proof q8 _ q54) :); have q56 := (Plot.app (Plot.app (@Scale.legal_mul G q8) q44) (Plot.app q46 (Plot.app q47 q55)) :); have q59 := (fun (q57 : NSA.Obj.El q8.obj) => @LT.lt.ne' _ _ ((Scale.res G (hnatCast (ifst (isnd (q4
     (ieval q9 q57))))) - 2) * (Scale.res G (hnatCast (ifst (isnd (q4 (ieval q9 q57))))) - 3) * (q45 + 20 * Scale.res G (hnatCast (ifst (q4 (ieval q9 q57)))))) _ (den_pos h (q10 q57)) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
     (@Scale.legal_invNZ G q8) q56) q59 (@plot_proof q8 _ q59) :); (Plot.app (Plot.app (@Scale.legal_mul G q8) q34) q60 :) :); (@plot_fun q2 (fun i => Good k (q4 i)) (fun i x => Scale.R G) (trivialSpace Unit) (Space.witness
     (internalSpace Dyn)) (fun i => instLawTrivialSpaceUnit (Good k (q4 i))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i hx => total R (ifst (q4 i)) (ifst (isnd (q4 i))) (q63 hx).right (isnd (isnd (q4 i))) * Scale.invNZ
     ((Scale.res' G (hnatCast (ifst (isnd (q4 i)))) (q63 hx).right - 2) * (Scale.res' G (hnatCast (ifst (isnd (q4 i)))) (q63 hx).right - 3) * (q45 + 20 * Scale.res' G (hnatCast (ifst (q4 i))) (q63 hx).left)) (q64 (q65 hx))) q62 :) :);
     (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => Good k x → Scale.R G) (internalSpace Dyn) (Space.hom (trivialSpace Unit) (Space.witness (internalSpace Dyn))) (fun i => instLawElInternalSpaceDyn q6) (fun i x => instLawForallHom)
        (fun i x hx => total R (ifst x) (ifst (isnd x)) (q63 hx).right (isnd (isnd x)) * Scale.invNZ ((Scale.res' G (hnatCast (ifst (isnd x))) (q63 hx).right - 2) * (Scale.res' G (hnatCast (ifst (isnd x)))
        (q63 hx).right - 3) * (q45 + 20 * Scale.res' G (hnatCast (ifst x)) (q63 hx).left)) (q64 (q65 hx))) q67 :))

open Classical in
/-- Single step: peel at base `n`; shrink for larger `n`. -/
def next (k : ℕˢ) (x : State) (s : Coins k) : State :=
  if ifst (isnd x) = base k then
    ipair (ifst x - 1) (ipair (width k) (twice (isnd (isnd x))))
  else
    ipair (ifst x) (ipair (ifst (isnd x)-1) (down (ifst (isnd x)-1) (isnd (isnd x)) s))

abbrev node (d n : ℕˢ) (F : Hy Stack) : State := ipair d (ipair n F)

variable {d n : ℕˢ} {F : Hy Stack}

@[simp] lemma good_mk :
    Good k (node d n F) ↔ d ≤ k ∧ base k ≤ n ∧ n ≤ width k := by simp [Good,node]

lemma mk_mod (h : Ready G k) (hx : Good k (node d n F)) : G.Mod d ∧ G.Mod n := by
  simpa [node] using bounded h hx

lemma merit_mk (h : Ready G k) (hx : Good k (node d n F)) :
    R.merit h (node d n F) hx =
      R.total d n (mk_mod h hx).2 F / den (G.res (base k)) (G.res n) (G.res d) := by
  simp [merit,node]

def countdown (k : ℕˢ) (x : State) := budget k (ifst x) (ifst (isnd x))

@[simp] lemma countdown_mk :
    countdown k (node d n F) = budget k d n := by simp [countdown,node]

def Advances (R : Runner X Y) (h : Ready G k) (x : State) (hx : Good k x) : Prop :=
  ∃ s : Coins k, ∃ hy,
    countdown k (next k x s) < countdown k x ∧ R.merit h x hx < R.merit h (next k x s) hy

set_option maxHeartbeats 4000000 in
lemma adv_peel (rule : R.Rules k) (h : Ready G k)
    (hx : Good k (node (d+1) (base k) F)) (pos : 0 < R.merit h _ hx) :
    R.Advances h _ hx := by
  obtain ⟨hd,_,bw⟩ := good_mk.mp hx
  have dk : d < k := hnat_lt.mpr hd

  obtain ⟨s⟩ := coins_nonempty k
  refine ⟨s,?_⟩
  have next_eq : next k (node (d+1) (base k) F) s =
      node d (width k) (twice F) := by
    simp [next,node,show d+1-1=d by (suffices q0 : ∀ {d : ℕ}, d + 1 - 1 = d from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat d 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (d + 1) _ (fun i => q2 i + 1)
                                          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :);
                                          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (d + 1) 1) _ q8 :); have q11 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q9 q3) (fun
                                          (q10 : ShelfModel.Sample) => @q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                        exact Transfer.doneClose _ _ q14); clear d adv_peel hx pos hd dk; intro d); omega]
  rw [next_eq]
  have hy := (good_mk (F := twice F)).mpr ⟨dk.le,bw,le_rfl⟩
  refine ⟨hy,?_,?_⟩
  · rw [countdown_mk,countdown_mk]
    unfold budget
    rw [add_mul,one_mul]
    (suffices q0 : ∀ {d k : ℕ}, d * (Nat.cast 100 * (k + 1) * Nat.cast 2) + Nat.cast 100 * (k + 1) * Nat.cast 2 < d * (Nat.cast 100 * (k + 1) * Nat.cast 2) + Nat.cast 100 * (k + 1) * Nat.cast 2 + Nat.cast 100 * (k + 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := width k
        have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
        let q24 := d * q6 + q6
        have q36 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 100)) :); have q34 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℕ 1) :);
          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q4 i + 1) q10 q13 :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q4 i + 1))
          (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q16 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.cast 100 * (q4 i + 1) * Nat.cast 2) q7 q18 :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat d q6) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (d * q6) _ (fun i =>
          q2 i * (Nat.cast 100 * (q4 i + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.cast 100 * (q4 i + 1) * Nat.cast 2) q21 q18 :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (d * q6) q6) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i =>
          q2 i * (Nat.cast 100 * (q4 i + 1) * Nat.cast 2) + Nat.cast 100 * (q4 i + 1) * Nat.cast 2) (@Transfer.Prog.models_empty q1) q23 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q24 (base k)) _
          (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q25 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q24 + base k) _ (fun i =>
          q2 i * (Nat.cast 100 * (q4 i + 1) * Nat.cast 2) + Nat.cast 100 * (q4 i + 1) * Nat.cast 2 + Nat.cast 100 * (q4 i + 1)) q25 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q27 :); have q30 := (fun
          (q29 : ShelfModel.Sample) => @q0 (q2 q29) (q4 q29) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
        exact Transfer.doneClose _ _ q36); rename_i qc0; clear k d adv_peel rule h hx pos hd qc0 bw dk s next_eq hy; intro d k); push_cast; omega
  · rw [merit_mk,merit_mk]
    rw [merit_mk] at pos
    have dm := (mk_mod h hy).1
    have rd : G.res (↑(d+1 : ℕˢ)) = G.res d + 1 := by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 : (Hy ℝ) := hnatCast d + 1
                                                                  let q3 := Scale.res G q2
                                                                  let q4 := Scale.res G (hnatCast d) + 1
                                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                  let q7 := Tropic.Step.one q6
                                                                  let q8 := Scale.R.val q3
                                                                  let q9 := q2 - q8
                                                                  let q10 := Scale.R.val (Scale.res G (hnatCast d))
                                                                  let q11 := @Tropic.Op.sub q6 q8 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q10 (@Scale.R.val G 1))
                                                                  let q12 := @Tropic.Basis.mk q6 19 (@Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast d) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => q9))
                                                                    (@Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q11) fun h => q10) (@Tropic.fork q6 6 (fun (x33 : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                                                    (fixed ℝ)) _ q10 (@Scale.R.val G 1)) (Tropic.fork q6 7 (fun h => q8) fun h => hnatCast d - q10))))
                                                                  have q13 := Tropic.spot_intro q6 q12 0 (hnatCast d) 19 rfl rfl
                                                                  have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl) (@Eq.refl (Hy ℝ) q2)
                                                                  have q15 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                  have q16 := Tropic.Lin.ofGood _ _ true q7 false _ _ q13 (trop_hnatCast d)
                                                                  let q22 := Tropic.Step.two q6
                                                                  have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q12 7 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl)
                                                                    (Tropic.Op.subRow q6 q2 q8)
                                                                  have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 8 _ 19 rfl rfl) q10 _
                                                                    (@Tropic.spot_intro q6 q12 5 q10 19 rfl rfl) _ _ q13 (@Tropic.Op.subRow q6 _ q10)))
                                                                  have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q24
                                                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.radd q6 q12 q10 _ (@Tropic.spot_intro q6 q12 5 q10 19 rfl rfl) q7 _
                                                                    (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 6 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q12 q11 _
                                                                    (Tropic.spot_intro q6 q12 4 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 6 _ 19 rfl rfl) q8 _ (@Tropic.spot_intro q6 q12 7 q8 19 rfl rfl)
                                                                    (@Tropic.Op.subRow q6 q8 _))) _ q25
                                                                  have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (hnatCast d - q10)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) dm)
                                                                  have q72 := fun (q1 : ¬q3 = q4) => have q31 := (fun (q29 : Tropic.Good q6 false false q11) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) (@Iff.mpr _ _
                                                                    (@Tropic.Op.eqSub q6 q8 _) q29)) :); have q34 := (fun (q33 : q8 = Scale.R.val q4) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) q33) :); have q35 := (Tropic.Op.impApp _ _
                                                                    (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q34) :); have q37 := (fun (q32 : ¬Tropic.Cmp q6 (Scale.v G) q7 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q8 - Scale.R.val q4))
                                                                    (@Iff.refl _) q35 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q6 q12 4 q11 19 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q42 := (fun
                                                                    (q28 : Tropic.Cmp q6 q22 q11 (hnatCast d - q10)) => have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.weak q6 q12 _ q22 q11 _
                                                                    (Tropic.spot_intro q6 q12 4 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 8 _ 19 rfl rfl) q28 q31 (@Tropic.Mag.twoMark q6 _)) :);
                                                                    have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q12 8 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) dm)) (Tropic.Step.cmp_link _ _ _ _ q28 q31) _ q40 (@Tropic.checked q6 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :);
                                                                    have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q6 q12 8 _ 19 rfl rfl) q42 :); have q47 := (fun (q21 : ¬Tropic.Cmp q6 q22 q11 q9) =>
                                                                    have q27 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 3 q9 19 rfl rfl) q21 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 19 3))) q27 (Tropic.Pack.spot (Nat.pow 19 8)) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q26) _ q44 :);
                                                                    (Tropic.Lin.finish q6 q12 false q11 false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q6 q12 4 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                    (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                                    (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                    (Tropic.Pack.spot (Nat.pow 19 8)))) q45 0 (@Tropic.checked q6 q12 _ 19 rfl rfl) q31 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q31 :);
                                                                    have q50 := (fun (q20 : ¬Tropic.Cmp q6 (Scale.v G) q7 q9) => have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 q9 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) q20 q48 _ (@Tropic.Mag.plus q6 q12 _ _ q39 _ (@Tropic.Mag.weak q6 q12 _ q22 q11 _
                                                                    (Tropic.spot_intro q6 q12 4 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q6 q12 3 q9 19 rfl rfl) (Classical.byContradiction q47) q31 (@Tropic.Mag.twoMark q6 _)))
                                                                    (@Tropic.checked q6 q12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q52 := (fun (q19 : Tropic.Cmp q6 (Scale.v G) q2 q7) => @Iff.mp _ (¬Tropic.Cmp q6
                                                                    (Scale.v G) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q19) (Classical.byContradiction q50) :); have q56 := (fun
                                                                    (q54 : Tropic.Cmp q6 q22 q2 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q12 _ _ q7 _ (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) q2 _
                                                                    (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl) q52 (Tropic.Step.cmp_z _ _ _ _ q38) _ (@Tropic.Mag.weak q6 q12 _ q22 q2 _ (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl) q7 _
                                                                    (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) q54 (@Tropic.Step.cmp_z q6 _ q2 q7 q52) (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 q12 _ 19 rfl rfl)) :);
                                                                    have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) q56 :); have q66 := (fun (q18 : ¬Tropic.Good q6 true true q2) =>
                                                                    have q61 := (fun (q53 : ¬Tropic.Cmp q6 q22 q2 (hnatCast d)) => have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q57
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q53) :); have q59 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (@Tropic.Lin.ofZero q6 q12 _ q2 _ q14) _ q58 :); (Tropic.Lin.finish q6 q12 true q2 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) q59 0
                                                                    (@Tropic.checked q6 q12 _ 19 rfl rfl) q18 :) :); have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q52) :);
                                                                    have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) dm q62 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                                                    have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl) _ _ q13 (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q52)
                                                                    (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q7 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl) q52 (Tropic.Step.cmp_z _ _ _ _ q38) _ (Tropic.Mag.plus _ _ _ _ q63 _ q64) (@Tropic.checked q6 q12 _ 19 rfl rfl) :);
                                                                    (Tropic.Mag.finish _ _ q65 :) :); have q68 := (fun (q17 : Tropic.Promo q6 true q7 q2) => Tropic.Step.promo_sign _ _ _ _ q17 (Classical.byContradiction q66) :);
                                                                    have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q2 19 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q16
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q69 :);
                                                                    (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q70) 0 (@Tropic.checked q6 q12 _ 19 rfl rfl)
                                                                       (Tropic.Step.pos_one q6) :)
                                                                  exact Classical.byContradiction q72)
    have rw' : G.res (width k) = G.res (base k) * 2 := by
      unfold width; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 : (Hy ℝ) := hnatCast (base k) * 2
                                let q4 : (Hy ℝ) := hnatCast (base k)
                                let q5 := Scale.res G q4
                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                let q9 := Tropic.Step.one q8
                                let q11 := Scale.R.val (Scale.res G q3)
                                let q12 := q3 - q11
                                let q14 := Tropic.Step.two q8
                                let q15 := Scale.R.val q5
                                let q16 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val G 2)
                                let q17 := Tropic.Op.sub q8 q11 q16
                                have q18 := Tropic.Op.scaleMul q8 2 q15 q16 1 2 (Tropic.Op.flipMul q8 q15 2 q16 rfl) (Tropic.Op.castRow q8 2)
                                let q19 := q4 - q15
                                have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                let q21 := Tropic.Op.sub q8 100 q4
                                let q22 : (Tropic.Basis q8) := { base := nat_lit 415, env := Tropic.fork q8 (nat_lit 4) (Tropic.fork q8 (nat_lit 1) (Tropic.fork q8 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => q3) (Tropic.fork q8
                                                                   (nat_lit 2) (fun (h : ℕ) => q19) (Tropic.fork q8 (nat_lit 3) (fun (h : ℕ) => q12) fun (h : ℕ) => q17))) (Tropic.fork q8 (nat_lit 7) (Tropic.fork q8 (nat_lit 5) (fun
                                  (h : ℕ) => q16) (Tropic.fork q8 (nat_lit 6) (fun (h : ℕ) => q15) fun (h : ℕ) => q11)) (Tropic.fork q8 (nat_lit 8) (fun (h : ℕ) => q4) (Tropic.fork q8 (nat_lit 9) (fun (h : ℕ) => OfNat.ofNat (nat_lit 100))
                                  fun (h : ℕ) => q21))) }
                                have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q22 5 q16 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 6 q15 415 rfl rfl) _ _ q18
                                have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 4 q17 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 q16 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) (Tropic.Op.subRow q8 q11 q16)
                                have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
                                have q26 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q8 q4 2 q3 rfl) (Tropic.Op.castRow q8 2)
                                have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q4 415 rfl rfl) _ _ q26
                                have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) (Tropic.Op.subRow q8 q3 q11)
                                have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 q19 _ (@Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) q15 _ (Tropic.spot_intro q8 q22 6 q15 415 rfl rfl) q4 _
                                  (Tropic.spot_intro q8 q22 8 q4 415 rfl rfl) (@Tropic.Op.subRow q8 q4 q15))) 2
                                have q30 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29)
                                have q31 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q30)
                                have q34 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@And.left _ _ (@And.right _ _ (@size G k h)))
                                have q35 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q19) (@Iff.refl _) q34
                                let q41 := Scale.R.val (q5 * 2)
                                have q46 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 (hnatCast d - Scale.R.val (Scale.res G (hnatCast d)))) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) dm)
                                have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ q28) _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 q19 _ (Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) q15 _
                                  (Tropic.spot_intro q8 q22 6 q15 415 rfl rfl) q4 _ (Tropic.spot_intro q8 q22 8 q4 415 rfl rfl) (@Tropic.Op.subRow q8 q4 q15)) 2)
                                have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ q27) _ q62
                                have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.radd q8 q22 q21 _ (@Tropic.spot_intro q8 q22 10 q21 415 rfl rfl) q4 _ (Tropic.spot_intro q8 q22 8 q4 415 rfl rfl) _ _
                                  (@Tropic.spot_intro q8 q22 9 _ 415 rfl rfl) (@Tropic.Op.subRow q8 _ q4)) 2) _ q27
                                have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q22 _ (@Tropic.Lin.rscale q8 q22 _ _ (@Tropic.spot_intro q8 q22 9 _ 415 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) 1 100
                                  (@Tropic.Op.castRow q8 100)) 2) _ q79
                                have q81 := @Iff.mp _ (Tropic.Good q8 true true q21) (Tropic.Op.leSub q8 100 q4) (@And.left _ _ (@size G k h))
                                have q82 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q22 10 q21 415 rfl rfl) q81
                                have q83 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 10))) q82 2
                                have q88 := fun (q78 : ¬Tropic.Promo q8 true q9 q3) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) q78 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q83
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 1))) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q80) _ q85 :);
                                  (Tropic.Lin.finish q8 q22 true q9 true (Tropic.Pack.spot (Nat.pow 415 0)) (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 0)) 100))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 415 10)) (Tropic.Pack.spot (Nat.pow 415 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                     (Nat.pow 415 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 10))) 2)
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 1))))) q86 199 (@Tropic.checked q8 q22 _ 415 rfl rfl) (Tropic.Step.pos_one q8) :)
                                have q89 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q88)
                                have q118 := fun (q1 : ¬Scale.res G q3 = q5 * 2) => have q38 := (fun (q36 : Tropic.Good q8 false false q17) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 q11 q16) q36)) :);
                                  have q42 := (fun (q40 : q11 = q41) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) q40) :); have q43 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (Iff.mpr (@Iff.refl _) q42) :); have q45 := (fun
                                  (q39 : ¬Tropic.Cmp q8 (Scale.v G) q9 q17) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q11 - q41)) (@Iff.refl _) q43 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q17 415 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.rootMark q8 (Scale.v G)) :);
                                  have q50 := (fun (q33 : Tropic.Cmp q8 q14 q17 q19) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 4 q17 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) q33 q38
                                  (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) q35
                                  (Tropic.Step.cmp_link _ _ _ _ q33 q38) _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) (@Tropic.checked q8 q22 _ 415 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :);
                                  have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) q50 :); have q52 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 415 2)) q51 2 :); have q55 := (fun
                                  (q13 : ¬Tropic.Cmp q8 q14 q17 q12) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) q13 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 415 3))) q32 _ q52 :); (Tropic.Lin.finish q8 q22 false q17 false (Tropic.Pack.spot (Nat.pow 415 4)) (@Tropic.spot_intro q8 _ 4 q17 415 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 6)) 2)))) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 415 4)) (Tropic.Pack.spot (Nat.pow 415 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 415 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 415 3))
                                  (Tropic.Pack.spot (Nat.pow 415 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 415 2))
                                  (Tropic.Pack.spot (Nat.pow 415 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 8))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 3))) (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 415 2)) 2))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q53) 0 (@Tropic.checked q8 q22 _ 415 rfl rfl) q38 :) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q38 :);
                                  have q58 := (fun (q10 : ¬Tropic.Cmp q8 (Scale.v G) q9 q12) => have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 q12 415 rfl rfl) _ _
                                  (@Tropic.spot_intro q8 _ 0 q9 415 rfl rfl) q10 q56 _ (@Tropic.Mag.plus q8 q22 _ _ q47 _ (@Tropic.Mag.weak q8 q22 _ q14 q17 _ (Tropic.spot_intro q8 q22 4 q17 415 rfl rfl) q12 _
                                  (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) (Classical.byContradiction q55) q38 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q22 _ 415 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :);
                                  have q60 := (fun (q6 : Tropic.Cmp q8 (Scale.v G) q3 q9) => @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q6) (Classical.byContradiction q58) :);
                                  have q73 := (fun (q68 : Tropic.Cmp q8 q14 q3 q11) => have q69 := (Tropic.Step.cmp_link _ _ _ _ q68 (Tropic.Step.cmp_z _ _ _ _ q60) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) (@Scale.R.mod G _) q69 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) q68 (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q8 (Scale.v G)) :);
                                  have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q46) _
                                  (Tropic.Mag.plus _ _ _ _ q70 _ q71) (@Tropic.checked q8 q22 _ 415 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                  (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) q73 :); have q91 := (fun (q67 : ¬Tropic.Promo q8 true q3 q12) => have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                  (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) q67 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 7))) q74 (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 415 3))) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q3 _ q28) _ q76 :); (Tropic.Lin.finish q8 q22 true q3 true (Tropic.Pack.spot (Nat.pow 415 1))
                                  (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 415 3)) (Tropic.Pack.spot (Nat.pow 415 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 415 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 3))))) q77 0 (@Tropic.checked q8 q22 _ 415 rfl rfl) q89 :) :);
                                  have q92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91) :); have q93 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) _ _
                                  (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) q92 (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q97 := (fun (q64 : Tropic.Promo q8 false q12 q11) =>
                                  have q65 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q64) q56 :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) _ _
                                  (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) (@Scale.R.mod G _) q65 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q94 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) _ _
                                  (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64) q56 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q95 := (Tropic.Mag.plus _ _ _ _ q66 _
                                  (Tropic.Mag.plus _ _ _ _ q93 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) q60
                                  (Tropic.Step.cmp_z _ _ _ _ q46) _ q95 (@Tropic.checked q8 q22 _ 415 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                  (Tropic.spot_intro q8 q22 7 q11 415 rfl rfl) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q63) (Tropic.Pack.spot (Nat.pow 415 7)) q98 :); have q105 := (fun
                                  (q100 : Tropic.Promo q8 true q12 q15) => have q101 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100) q56 :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q8 q22 6 q15 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) (@Scale.R.mod G q5) q101 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q103 := (Tropic.Mag.plus _ _ _ _ q102 _
                                  (@Tropic.Mag.plus q8 q22 _ _ q93 _ (@Tropic.Mag.weak q8 q22 _ q14 q12 _ (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) q15 _ (Tropic.spot_intro q8 q22 6 q15 415 rfl rfl)
                                  (Tropic.Step.promo_cmp _ _ _ _ q100) q56 (Tropic.Mag.twoMark q8 (Scale.v G)))) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) _ _
                                  (Tropic.spot_intro q8 q22 1 q3 415 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q46) _ q103 (@Tropic.checked q8 q22 _ 415 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :) :);
                                  have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q22 6 q15 415 rfl rfl) q105 :); have q107 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 6))) q106 2 :);
                                  have q111 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q91) :); have q113 := (fun (q61 : ¬Tropic.Promo q8 true q12 q19) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                  (Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) q61 :); have q109 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 2))) q108 2 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ q99 _
                                  (Tropic.Lin.plus _ _ _ _ _ q107 _ q109) :); (Tropic.Lin.finish q8 q22 true q12 true (Tropic.Pack.spot (Nat.pow 415 3)) (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 415 8)) 2)))) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 415 3)) (Tropic.Pack.spot (Nat.pow 415 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 1))))) (Tropic.Pack.times
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 415 2)) (Tropic.Pack.spot (Nat.pow 415 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 8)))) 2))) (Tropic.Pack.spot (Nat.pow 415 7)))
                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 415 2))) 2))) q110 0
                                  (@Tropic.checked q8 q22 _ 415 rfl rfl) q111 :) :); have q114 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113) :); have q115 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                  (Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) _ _ (Tropic.spot_intro q8 q22 0 q9 415 rfl rfl) q35 (Tropic.Step.cmp_link _ q14 _ _ q114 q56) :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _
                                  (@Tropic.Mag.plus q8 q22 _ _ q93 _ (@Tropic.Mag.weak q8 q22 _ q14 q12 _ (Tropic.spot_intro q8 q22 3 q12 415 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 2 q19 415 rfl rfl) q114 q56 (Tropic.Mag.twoMark q8
                                  (Scale.v G)))) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 415 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 415 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q46) _ q116
                                  (@Tropic.checked q8 q22 _ 415 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :)
                                exact Classical.byContradiction q118)
    rw [rd] at pos
    rw [rd,rw']
    have db : (100 : ℝˢ) * d ≤ base k := by
      (suffices q0 : ∀ {d k : ℕ}, d + OfNat.ofNat (nat_lit 1) ≤ k → HMul.hMul (α := ℝ) (Nat.cast (nat_lit 100)) (Nat.cast d) ≤ Nat.cast (Nat.cast (nat_lit 100) * (k + OfNat.ofNat (nat_lit 1))) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
          have q15 := @instMulHy._proof_1 ℝ Real.instMul 100 (hnatCast d)
          have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat d 1) _ q7 :);
            have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (d + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q8 :); have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
            have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q9 q5 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q33 := (fun (q12 : Reidx q1)
            (q13 : ∀ (i : ShelfModel.Sample), q2 (q12.run i) + 1 ≤ q4 (q12.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q12.stage)
            (@Transfer.tr_std q12.stage ℝ (Nat.cast 100)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :);
            have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast d) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast d) _ (fun i => Nat.cast (q2 (q12.run i))) q16 q18 :);
            have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (100 * hnatCast d) _ (fun i => Nat.cast 100 * Nat.cast (q2 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q19) :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℕ (Nat.cast 100)) :); have q22 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22
            (@Transfer.tr_std q12.stage ℕ 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q4
            (q12.run i) + 1) q21 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i =>
            Nat.cast 100 * (q4 (q12.run i) + 1)) (@Transfer.Prog.models_empty q12.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (base k)) _ q27 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (base k)) _ (fun i => Nat.cast (Nat.cast 100 * (q4 (q12.run i) + 1))) q20 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (Transfer.finish _ _ q30 (fun (q31 : ShelfModel.Sample) => q0 (q13 q31)) :); (Transfer.doneBase q12.stage _ q32 :) :); (Transfer.dischargeProof _ _ _ hd _ q11 q33 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
          exact Transfer.doneClose _ _ q38); rename_i qc0; clear k d adv_peel rule h hx pos hd qc0 bw dk s next_eq hy dm rd rw'; intro d k hd); push_cast at *; exact_mod_cast (show 100*d≤100*(k+1) by omega)
    exact peel_num (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                        let q3 : (Scale.R G) := 100
                        let q4 : (Hy ℝ) := hnatCast (base k)
                        let q5 := Scale.res G q4
                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                        let q8 := Scale.R.val q5
                        let q9 := Tropic.Op.sub q7 100 q8
                        let q10 := Tropic.Op.sub q7 100 q4
                        let q11 := q4 - q8
                        let q12 := Tropic.Step.one q7
                        let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q8) fun h => 100)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q10) fun h => q4)
                          (Tropic.fork q7 5 (fun h => q11) fun h => q12)) }
                        have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 100 13 rfl rfl) (Tropic.Op.subRow q7 100 q8)
                        have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 100 13 rfl rfl) (Tropic.Op.subRow q7 100 q4)
                        have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q4 13 rfl rfl) (Tropic.Op.subRow q7 q4 q8)
                        have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                        have q18 := @Iff.mp _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 100 q4) (@And.left _ _ (@size G k h))
                        have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q13 3 q10 13 rfl rfl) q18
                        have q21 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@And.left _ _ (@And.right _ _ (@size G k h)))
                        have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q11) (@Iff.refl _) q21
                        have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q38 := fun (q36 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q36)
                        have q39 := Tropic.Step.cmp_link q7 (Scale.v G) 2 q12 (@Scale.R.mod G 2) q38
                        have q51 := fun (q1 : ¬q3 ≤ q5) => have q25 := (fun (q23 : Tropic.Good q7 false false q9) => have q24 := (@Iff.mpr (Scale.R.val q3 ≤ q8) (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 100 q8)
                          (Tropic.Step.of_zero _ _ true q23) :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q24) :) :); have q31 := (fun (q28 : Scale.R.val q3 = q8) => have q29 := (@Iff.mp (Scale.R.val q3 = q8) (Tropic.Good q7 false false q9)
                          (Tropic.Op.eqSub q7 100 q8) q28 :); have q30 := (@Iff.mpr (Scale.R.val q3 ≤ q8) (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 100 q8) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr
                          (@RTrop.le G q3 q5) q30) :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q27 : ¬Tropic.Cmp q7 (Scale.v G) q12 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
                          (Scale.R.val q3 - q8)) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl)
                          (Classical.byContradiction q34) q39 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q43 := (fun (q20 : Tropic.Promo q7 true q9 q11) => have q26 := (Tropic.Step.cmp_link _ (Tropic.Step.two q7) _ _
                          (Tropic.Step.promo_cmp _ _ _ _ q20) q25 :); have q41 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl)
                          (Tropic.Step.promo_cmp _ _ _ _ q20) q25 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) _ _
                          (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) q22 q26 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) (@Tropic.checked q7 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :);
                          have q44 := (Tropic.Lin.ofNotPromo q7 q13 q9 true q11 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 13 3))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q17) _ q45 :); have q49 := (fun
                          (q47 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q7 100 q8) q47)) :);
                          (Tropic.Lin.finish q7 q13 true q9 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                             (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q46 0
                             (@Tropic.checked q7 q13 _ 13 rfl rfl) q49 :)
                        exact Classical.byContradiction q51)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := Scale.res G (hnatCast d)
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   let q5 := Tropic.Step.zero q4
                                                                   let q6 := Scale.R.val q2
                                                                   let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                                                                   let q8 := hnatCast d - q6
                                                                   let q9 := Tropic.Step.one q4
                                                                   let q10 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q5)) (Tropic.fork q4 3 (fun h =>
                                                                     q8) (Tropic.fork q4 4 (fun h => q9) fun h => hnatCast d)) }
                                                                   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q5 9 rfl rfl)
                                                                     (Tropic.Op.subRow q4 q5 q6)
                                                                   have q12 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                   have q13 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q4 q10 2 q5 9 rfl rfl) rfl
                                                                   let q15 := Tropic.Step.two q4
                                                                   have q17 := Tropic.spot_intro q4 q10 5 (hnatCast d) 9 rfl rfl
                                                                   have q18 := Tropic.Lin.ofGood q4 q10 true q6 false (hnatCast d) (Tropic.Pack.spot (Nat.pow 9 5)) q17 (trop_hnatCast d)
                                                                   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) _ _ q17 (Tropic.Op.subRow q4 (hnatCast d) q6)
                                                                   have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q42 := fun (q40 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q40)
                                                                   have q43 := Tropic.Step.cmp_link q4 (Scale.v G) 2 q9 (@Scale.R.mod G 2) q42
                                                                   have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) dm)
                                                                   have q47 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 9 0))))))) 9 rfl rfl
                                                                   have q54 := fun (q1 : ¬0 ≤ q2) => have q24 := (fun (q23 : Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q23) :); have q26 := (fun
                                                                     (q16 : ¬Tropic.Promo q4 true q6 q8) => have q19 := (Tropic.Lin.ofNotPromo q4 q10 q6 true q8 (Tropic.Pack.spot (Nat.pow 9 3))
                                                                     (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) q16 :); have q20 := (Tropic.Lin.plus q4 q10 true q6 (Tropic.Pack.spot (Nat.pow 9 5)) q18 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 9 3))) q19 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) _ q20 :); (Tropic.Lin.finish q4 q10 true q6 false (Tropic.Pack.spot
                                                                     (Nat.pow 9 1)) (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                                                     (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 9 3))))) q22 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q24 :) :); have q27 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26) :); have q30 := (fun
                                                                     (q28 : Tropic.Good q4 false false q6) => have q29 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q4 q6 false q28) :); (q1 q29 :) :);
                                                                     have q35 := (fun (q32 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q33 := (Tropic.Step.of_zero q4 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q6) q32) :);
                                                                     have q34 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) q33 :); (q1 q34 :) :); have q36 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr
                                                                     (@Iff.refl _) q35) :); have q38 := (fun (q31 : ¬Tropic.Cmp q4 (Scale.v G) q9 q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q7) (@Iff.refl _) q36 (@Iff.mpr _ _
                                                                     (@Iff.refl _) q31) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 4 q9 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl)
                                                                     (Classical.byContradiction q38) q43 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q49 := (fun (q14 : Tropic.Cmp q4 q15 q7 q6) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _
                                                                     (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q15 q6 _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) q27 q30
                                                                     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q15 q7 _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q14
                                                                     (@Tropic.Step.cmp_link q4 _ q9 q7 (Classical.byContradiction q38) q43) (@Tropic.Mag.twoMark q4 _))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q9 9 rfl rfl) q46 (Tropic.Step.cmp_link _ q15 _ _ q27 q30) _ q45 q47 :);
                                                                     (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q49 :);
                                                                     have q51 := (@Tropic.Lin.plus.{0} q4 q10 false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q13 (Tropic.Pack.spot (Nat.pow 9 1)) q50 :);
                                                                     have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q43 :);
                                                                     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q51) 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q52 :)
                                                                   exact Classical.byContradiction q54)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                                                                              let q3 := 100 * Scale.res G (hnatCast d)
                                                                                                              let q4 : (Hy ℝ) := hnatCast (base k)
                                                                                                              let q5 := Scale.res G q4
                                                                                                              have q6 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@And.left _ _ (@And.right _ _ (@size G k h)))
                                                                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                                              let q9 := Tropic.Step.one q8
                                                                                                              let q10 := Scale.R.val q5
                                                                                                              let q11 := q4 - q10
                                                                                                              have q12 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) q6
                                                                                                              let q14 := Scale.R.val (Scale.res G (hnatCast d))
                                                                                                              let q15 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 100) q14
                                                                                                              let q16 := Tropic.Op.sub q8 q15 q10
                                                                                                              have q17 := Tropic.Op.scaleMul q8 100 q14 q15 1 100 rfl (Tropic.Op.castRow q8 100)
                                                                                                              let q18 := Tropic.Op.sub q8 (100 * hnatCast d) q4
                                                                                                              let q19 := hnatCast d - q14
                                                                                                              let q20 : (Tropic.Basis q8) := { base := nat_lit 615, env := Tropic.fork q8 (nat_lit 4) (Tropic.fork q8 (nat_lit 1)
                                                                                                                                                 (Tropic.fork q8 (nat_lit 0) (fun (h : ℕ) => q11) fun (h : ℕ) => q9) (Tropic.fork q8 (nat_lit 2)
                                                                                                                                                 (fun (h : ℕ) => q16) (Tropic.fork q8 (nat_lit 3) (fun (h : ℕ) => q15) fun (h : ℕ) => q14)))
                                                                                                                                                 (Tropic.fork q8 (nat_lit 7) (Tropic.fork q8 (nat_lit 5) (fun (h : ℕ) => q10) (Tropic.fork q8
                                                                                                                (nat_lit 6) (fun (h : ℕ) => OfNat.ofNat (nat_lit 100) * hnatCast d) fun (h : ℕ) => hnatCast d)) (Tropic.fork q8 (nat_lit 8) (fun
                                                                                                                (h : ℕ) => q18) (Tropic.fork q8 (nat_lit 9) (fun (h : ℕ) => q4) fun (h : ℕ) => q19))) }
                                                                                                              have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q20 3 q15 615 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q8 q20 4 q14 615 rfl rfl) _ _ q17
                                                                                                              have q22 := Tropic.spot_intro q8 q20 6 (100 * hnatCast d) 615 rfl rfl
                                                                                                              have q23 := Tropic.spot_intro q8 q20 7 (hnatCast d) 615 rfl rfl
                                                                                                              have q24 := Tropic.Op.scaleMul q8 100 (hnatCast d) (100 * hnatCast d) 1 100 rfl (Tropic.Op.castRow q8 100)
                                                                                                              have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q16 _
                                                                                                                (@Tropic.spot_intro q8 q20 2 q16 615 rfl rfl) q10 _ (@Tropic.spot_intro q8 q20 5 q10 615 rfl rfl) q15 _
                                                                                                                (Tropic.spot_intro q8 q20 3 q15 615 rfl rfl) (@Tropic.Op.subRow q8 q15 q10))) _ (Tropic.Lin.rscale _ _ _ _ q22 _ _ q23 _ _ q24)
                                                                                                              have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q25
                                                                                                              have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 8 q18 615 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q8 q20 9 q4 615 rfl rfl) _ _ q22 (Tropic.Op.subRow q8 (100 * hnatCast d) q4)
                                                                                                              have q28 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q19 _
                                                                                                                (@Tropic.spot_intro q8 q20 10 q19 615 rfl rfl) q14 _ (Tropic.spot_intro q8 q20 4 q14 615 rfl rfl) _ _ q23
                                                                                                                (@Tropic.Op.subRow q8 _ q14))) 100
                                                                                                              have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 0 q11 615 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q8 q20 5 q10 615 rfl rfl) _ _ (Tropic.spot_intro q8 q20 9 q4 615 rfl rfl) (Tropic.Op.subRow q8 q4 q10)
                                                                                                              have q30 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29)
                                                                                                              have q31 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q30)
                                                                                                              have q32 := @Iff.mp _ (Tropic.Good q8 true true q18) (Tropic.Op.leSub q8 (100 * hnatCast d) q4) db
                                                                                                              have q33 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q20 8 q18 615 rfl rfl) q32
                                                                                                              have q34 := Tropic.Lin.plus q8 q20 true q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 615 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 4)) 100)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 2)) (Tropic.Pack.spot (Nat.pow 615 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 3))))) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 615 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 7)) 100))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 8))
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 6)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 10)) (Tropic.Pack.spot (Nat.pow 615 4)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 7))))) 100) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 0)) (Tropic.Pack.spot (Nat.pow 615 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 9))))))) q31
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 8))) q33
                                                                                                              let q37 := Scale.R.val q3
                                                                                                              let q40 := Tropic.Step.two q8
                                                                                                              have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              have q53 := fun (q51 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2)
                                                                                                                (Tropic.Step.of_zero _ _ true q51)
                                                                                                              have q54 := Tropic.Step.cmp_link q8 (Scale.v G) 2 q9 (@Scale.R.mod G 2) q53
                                                                                                              have q57 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q19) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) dm)
                                                                                                              have q58 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 1)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 2)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 2)))))) 615 rfl rfl
                                                                                                              have q72 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 1)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 2)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 2)))))) 615 rfl rfl
                                                                                                              have q74 := fun (q1 : ¬q3 ≤ q5) => have q39 := (fun (q36 : Tropic.Good q8 false false q16) => have q38 := (@Iff.mpr (q37 ≤ q10)
                                                                                                                (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q15 q10) (Tropic.Step.of_zero _ _ true q36) :); (q1 (Iff.mpr
                                                                                                                (@RTrop.le G q3 q5) q38) :) :); have q46 := (fun (q43 : q37 = q10) => have q44 := (@Iff.mp (q37 = q10)
                                                                                                                (Tropic.Good q8 false false q16) (Tropic.Op.eqSub q8 q15 q10) q43 :); have q45 := (@Iff.mpr (q37 ≤ q10)
                                                                                                                (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q15 q10) (Tropic.Step.of_zero _ _ true q44) :); (q1 (Iff.mpr
                                                                                                                (@RTrop.le G q3 q5) q45) :) :); have q47 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q46) :);
                                                                                                                have q49 := (fun (q42 : ¬Tropic.Cmp q8 (Scale.v G) q9 q16) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q37 - q10)) (@Iff.refl _) q47
                                                                                                                (@Iff.mpr _ _ (@Iff.refl _) q42) :); have q55 := (Tropic.Mag.weak q8 q20 (Scale.v G) (Scale.v G) q9 (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 1)) (Tropic.spot_intro q8 q20 1 q9 615 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 615 2))
                                                                                                                (Tropic.spot_intro q8 q20 2 q16 615 rfl rfl) (Classical.byContradiction q49) q54 (Tropic.Mag.rootMark q8 (Scale.v G)) :);
                                                                                                                have q60 := (fun (q35 : Tropic.Promo q8 false q16 q19) => have q41 := (Tropic.Step.cmp_link _ q40 _ _
                                                                                                                (Tropic.Step.promo_cmp _ _ _ _ q35) q39 :); have q56 := (Tropic.Mag.weak _ _ _ q40 _ _
                                                                                                                (Tropic.spot_intro q8 q20 2 q16 615 rfl rfl) _ _ (Tropic.spot_intro q8 q20 10 q19 615 rfl rfl)
                                                                                                                (Tropic.Step.promo_cmp _ _ _ _ q35) q39 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro q8 q20 10 q19 615 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 615 rfl rfl) q57 q41 _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q55 _ q56) q58 :); (Tropic.Mag.finish _ _ q59 :) :);
                                                                                                                have q61 := (Tropic.Lin.ofNotPromo q8 q20 q16 false q19 (Tropic.Pack.spot (Nat.pow 615 10))
                                                                                                                (Tropic.spot_intro q8 q20 10 q19 615 rfl rfl) q60 :); have q62 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 10)) q61 100 :); have q67 := (fun (q65 : Tropic.Good q8 true true q16) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q5)
                                                                                                                (@Iff.mpr _ _ (Tropic.Op.leSub q8 q15 q10) q65)) :); have q69 := (fun (q13 : ¬Tropic.Promo q8 true q16 q11) =>
                                                                                                                have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q11 615 rfl rfl) q13 :);
                                                                                                                have q64 := (Tropic.Lin.plus _ _ _ _ _ q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 0))) q63 :);
                                                                                                                (Tropic.Lin.finish q8 q20 true q16 true (Tropic.Pack.spot (Nat.pow 615 2)) (@Tropic.spot_intro q8 _ 2 q16 615 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 615 4)) 100))))
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 2)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 615 7)) 100))))) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 8)) (Tropic.Pack.spot (Nat.pow 615 9))) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 10)) (Tropic.Pack.spot (Nat.pow 615 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 7))))) 100) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 615 0)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 615 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 615 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 615 10)) 100) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 615 0))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q64) 0 (@Tropic.checked q8 q20 _ 615 rfl rfl) q67 :) :);
                                                                                                                have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q71 := (Tropic.Mag.weak _ _ _ q40 _ _
                                                                                                                (Tropic.spot_intro q8 q20 2 q16 615 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q11 615 rfl rfl) q70 q39 (Tropic.Mag.twoMark q8
                                                                                                                (Scale.v G)) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q11 615 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q8 q20 1 q9 615 rfl rfl) q12 (Tropic.Step.cmp_link _ q40 _ _ q70 q39) _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q55 _ q71) q72 :); (Tropic.Mag.finish _ _ q73 :)
                                                                                                              exact Classical.byContradiction q74)) pos
      (total_twice rule dk (size h).2.1 _)

set_option maxHeartbeats 4000000 in
lemma adv_shrink [Flat Y] (rule : R.Rules k) (h : Ready G k) (bn : base k ≤ n)
    (hx : Good k (node d (n+1) F)) (pos : 0 < R.merit h _ hx) :
    R.Advances h _ hx := by
  obtain ⟨hd,_,nw⟩ := good_mk.mp hx
  have nw' : n < width k := hnat_lt.mpr nw
  have ne : n+1 ≠ base k := by (suffices q0 : ∀ {k n : ℕ}, Nat.cast 100 * (k + 1) ≤ n → ¬n + 1 = Nat.cast 100 * (k + 1) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                   have q35 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                     (Nat.cast 100)) :); have q33 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                     have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℕ 1) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@instAddHy._proof_1 ℕ instAddNat k 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1) q7 q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q2 i + 1))
                                     (@Transfer.Prog.models_empty q1) q12 :); have q31 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q13 q5 :);
                                     have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q30 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), Nat.cast 100 * (q2 (q16.run i) + 1) ≤ q4 (q16.run i)) =>
                                     have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q5 q16) :); have q19 := (Transfer.Prog.models_push _
                                     (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q18 (@Transfer.tr_std q16.stage ℕ 1) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q19 :);
                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℕ (Nat.cast 100)) :);
                                     have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q23 := (Transfer.Prog.models_push _
                                     (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q16.stage ℕ 1) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q23 :);
                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 (q16.run i) + 1) q21 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100
                                     (k + 1)) _ q25 :); have q27 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ (base k) _ _ q20 q26) :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0 (q17 q28)) :);
                                     (Transfer.doneBase q16.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ bn _ q15 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :)
                                   exact Transfer.doneClose _ _ q35); rename_i qc0; clear k n adv_shrink rule h bn hx pos hd qc0 nw nw'; intro k n bn); omega
  have hy (F) : Good k (node d n F) := good_mk.mpr ⟨hd,bn,nw'.le⟩
  obtain ⟨dm,nm⟩ := mk_mod h (hy F)
  obtain ⟨s,speed⟩ := total_down rule hd nm
    (size h).2.2.1 nw' (size h).2.2.2.1 (by (suffices q0 : ∀ {k : ℕ}, 0 < Nat.cast 100 * (k + 1) * Nat.cast 2 * (Nat.cast 100 * (k + 1) * Nat.cast 2) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q5 := @instMulHy._proof_1 ℕ instMulNat (width k) (width k)
                                                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                  have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 100)) :); have q23 := (fun
                                                  (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q1 ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@instAddHy._proof_1 ℕ instAddNat k 1) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1) q8 q11 :);
                                                  have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i =>
                                                  Nat.cast 100 * (q2 i + 1)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q14 (@Transfer.tr_std q1 ℕ
                                                  (Nat.cast 2)) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                  (width k) _ (fun i => Nat.cast 100 * (q2 i + 1) * Nat.cast 2) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (width k) _ (fun i =>
                                                  Nat.cast 100 * (q2 i + 1) * Nat.cast 2) q17 q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (shots k) _ (fun i =>
                                                  Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q18) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                  ρ.1.2 < ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => @q0 (q2 q21)) :); (Transfer.doneBase q1 _ q22 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                                exact Transfer.doneClose _ _ q25); rename_i qc0; clear k adv_shrink rule h bn hx pos hd qc0 nw nw' ne hy; intro k); push_cast; positivity) F
  refine ⟨s,?_⟩
  have eqn : next k (node d (n+1) F) s = node d n (down n F s) := by
    simp [next,node,ne,show n+1-1=n by (suffices q0 : ∀ {n : ℕ}, n + 1 - 1 = n from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                             have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q2 i + 1)
                                             (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :);
                                             have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (n + 1) 1) _ q8 :); have q11 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q9 q3) (fun
                                             (q10 : ShelfModel.Sample) => @q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                           exact Transfer.doneClose _ _ q14); rename_i qc0; clear n adv_shrink bn hx pos qc0 nw nw' ne hy nm speed; intro n); omega]
  rw [eqn]
  refine ⟨hy _,?_,?_⟩
  · rw [countdown_mk,countdown_mk]
    (suffices q0 : ∀ {d k n : ℕ}, d * (Nat.cast 100 * (k + 1) * Nat.cast 2) + n < d * (Nat.cast 100 * (k + 1) * Nat.cast 2) + (n + 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
        have q26 := @instAddHy._proof_1 ℕ instAddNat (d * width k) (n + 1)
        have q42 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 100)) :); have q40 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q38 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q1 ℕ 1) :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q4 i + 1) q11 q14 :);
          have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q4 i + 1))
          (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q17 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (width k) _ (fun i => Nat.cast 100 * (q4 i + 1) * Nat.cast 2) q8 q19 :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat d (width k)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (d * width k) _ (fun i =>
          q2 i * (Nat.cast 100 * (q4 i + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q1) q21 :); have q36 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 n q6) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ n _ q6 q22 q7 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (d * width k) n) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (budget k d n) _ (fun i =>
          q2 i * (Nat.cast 100 * (q4 i + 1) * Nat.cast 2) + q6 i) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q6 (@Transfer.Prog.models_empty q1) q7 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q1 ℕ 1) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q28 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q6 i + 1) q22 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (budget k d (n + 1)) _ (fun i =>
          q2 i * (Nat.cast 100 * (q4 i + 1) * Nat.cast 2) + (q6 i + 1)) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q30) :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q31 :); have q34 := (fun
          (q33 : ShelfModel.Sample) => @q0 (q2 q33) (q4 q33) (q6 q33) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
        exact Transfer.doneClose _ _ q42); rename_i qc0; clear k d n adv_shrink rule h bn hx pos hd qc0 nw nw' ne hy dm nm s speed eqn; intro d k n); omega
  · rw [merit_mk,merit_mk]
    rw [merit_mk] at pos
    have rn : G.res (↑(n+1 : ℕˢ)) = G.res n + 1 := by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 : (Hy ℝ) := hnatCast n + 1
                                                                  let q3 := Scale.res G q2
                                                                  let q4 := Scale.res G (hnatCast n) + 1
                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                  let q8 := Tropic.Step.one q7
                                                                  let q10 := Scale.R.val q3
                                                                  let q11 := q2 - q10
                                                                  let q13 := Tropic.Step.two q7
                                                                  let q14 := Scale.R.val (Scale.res G (hnatCast n))
                                                                  let q15 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q14 (@Scale.R.val G 1)
                                                                  let q16 := Tropic.Op.sub q7 q10 q15
                                                                  let q17 : (Tropic.Basis q7) := { base := nat_lit 19, env := Tropic.fork q7 (nat_lit 3) (Tropic.fork q7 (nat_lit 1) (Tropic.fork q7 (nat_lit 0) (fun (h : ℕ) => q8) fun
                                                                                                     (h : ℕ) => q2) (Tropic.fork q7 (nat_lit 2) (fun (h : ℕ) => q14) fun (h : ℕ) => q11)) (Tropic.fork q7 (nat_lit 5) (Tropic.fork q7
                                                                    (nat_lit 4) (fun (h : ℕ) => q16) fun (h : ℕ) => q15) (Tropic.fork q7 (nat_lit 6) (fun (h : ℕ) => q10) (Tropic.fork q7 (nat_lit 7) (fun (h : ℕ) => hnatCast n) fun (h : ℕ) =>
                                                                    hnatCast n - q14))) }
                                                                  have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q17 5 q15 19 rfl rfl)
                                                                    (@Eq.refl (Hy ℝ) q15)
                                                                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 4 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q17 5 q15 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q17 6 q10 19 rfl rfl) (Tropic.Op.subRow q7 q10 q15)
                                                                  have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                                  have q21 := Tropic.spot_intro q7 q17 7 (hnatCast n) 19 rfl rfl
                                                                  have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) rfl
                                                                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q11 _ (@Tropic.spot_intro q7 q17 3 q11 19 rfl rfl) q10 _
                                                                    (Tropic.spot_intro q7 q17 6 q10 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 q10))) _ (@Tropic.Lin.radd q7 q17 _ _
                                                                    (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) q14 _ (Tropic.spot_intro q7 q17 2 q14 19 rfl rfl) _ _ q21 (@Tropic.Op.subRow q7 _ q14))
                                                                  have q24 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                                                  have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  have q39 := fun (q37 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q37)
                                                                  have q40 := Tropic.Step.cmp_link q7 (Scale.v G) 2 q8 (@Scale.R.mod G 2) q39
                                                                  have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ q22) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _
                                                                    (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) q14 _ (Tropic.spot_intro q7 q17 2 q14 19 rfl rfl) _ _ q21 (@Tropic.Op.subRow q7 _ q14)))
                                                                  have q76 := fun (q1 : ¬q3 = q4) => have q29 := (fun (q27 : Tropic.Good q7 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) (@Iff.mpr _ _
                                                                    (@Tropic.Op.eqSub q7 q10 q15) q27)) :); have q32 := (fun (q31 : q10 = Scale.R.val q4) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) q31) :); have q33 := (Tropic.Op.impApp _ _
                                                                    (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q32) :); have q35 := (fun (q30 : ¬Tropic.Cmp q7 (Scale.v G) q8 q16) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q10 - Scale.R.val q4))
                                                                    (@Iff.refl _) q33 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q17 4 q16 19 rfl rfl) (Classical.byContradiction q35) q40 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q44 := (fun (q26 : Tropic.Cmp q7 q13 q16
                                                                    (hnatCast n - q14)) => have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q7 q17 _ q13 q16 _ (Tropic.spot_intro q7 q17 4 q16 19 rfl rfl) _ _
                                                                    (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) q26 q29 (@Tropic.Mag.twoMark q7 _)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) nm))
                                                                    (Tropic.Step.cmp_link _ _ _ _ q26 q29) _ q42 (@Tropic.checked q7 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :);
                                                                    have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) q44 :); have q49 := (fun (q12 : ¬Tropic.Cmp q7 q13 q16 q11) =>
                                                                    have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 3 q11 19 rfl rfl) q12 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                    (Nat.pow 19 3)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q24) _ q46 :);
                                                                    (Tropic.Lin.finish q7 q17 false q16 true (Tropic.Pack.spot (Nat.pow 19 4)) (@Tropic.spot_intro q7 _ 4 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                    (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                                    (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 19 8))))) q47 0 (@Tropic.checked q7 q17 _ 19 rfl rfl) q29 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _
                                                                    (Classical.byContradiction q49) q29 :); have q52 := (fun (q9 : ¬Tropic.Cmp q7 (Scale.v G) q8 q11) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                    (@Tropic.spot_intro q7 _ 3 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 q8 19 rfl rfl) q9 q50 _ (@Tropic.Mag.plus q7 q17 _ _ q41 _ (@Tropic.Mag.weak q7 q17 _ q13 q16 _
                                                                    (Tropic.spot_intro q7 q17 4 q16 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q17 3 q11 19 rfl rfl) (Classical.byContradiction q49) q29 (@Tropic.Mag.twoMark q7 _)))
                                                                    (@Tropic.checked q7 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q54 := (fun (q5 : Tropic.Cmp q7 (Scale.v G) q2 q8) => @Iff.mp _ (¬Tropic.Cmp q7
                                                                    (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q5) (Classical.byContradiction q52) :); have q59 := (fun
                                                                    (q57 : Tropic.Cmp q7 q13 q2 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q17 _ _ q8 _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) q2 _
                                                                    (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) q54 q40 _ (@Tropic.Mag.weak q7 q17 _ q13 q2 _ (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) q8 _
                                                                    (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) q57 (@Tropic.Step.cmp_z q7 _ q2 q8 q54) (@Tropic.Mag.twoMark q7 _)) (@Tropic.checked q7 q17 _ 19 rfl rfl)) :);
                                                                    have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.ofZero _ _ false q2 _ q56) (Tropic.Pack.spot (Nat.pow 19 0)) q60 :); have q67 := (fun (q63 : Tropic.Cmp q7 q13 q2 (hnatCast n - q14)) =>
                                                                    have q64 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) nm)) (@Tropic.Step.cmp_link q7 q13 q2 _ q63 (@Tropic.Step.cmp_z q7 _ q2 q8 q54)) :);
                                                                    have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.weak q7 q17 _ q13 q2 _ (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) q63
                                                                    (@Tropic.Step.cmp_z q7 _ q2 q8 q54) (@Tropic.Mag.twoMark q7 _)) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) q54 q40 _ q65 (@Tropic.checked q7 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
                                                                    have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q17 8 _ 19 rfl rfl) q67 :); have q71 := (fun (q55 : ¬Tropic.Cmp q7 q13 q2 q14) =>
                                                                    have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 2 q14 19 rfl rfl) q55 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                    (Nat.pow 19 2)) q62 (Tropic.Pack.spot (Nat.pow 19 8)) q68 :); (Tropic.Lin.finish q7 q17 false q2 false (Tropic.Pack.spot (Nat.pow 19 1))
                                                                    (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.spot (Nat.pow 19 0)))
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q69) 0 (@Tropic.checked q7 q17 _ 19 rfl rfl)
                                                                    (Tropic.Step.cmp_z _ _ _ _ q54) :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q54) :);
                                                                    have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 19 rfl rfl) (@Scale.R.mod G (Scale.res G
                                                                    (hnatCast n))) q72 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q2 19 rfl rfl) _ _
                                                                    (Tropic.spot_intro q7 q17 2 q14 19 rfl rfl) (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                                    have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 19 rfl rfl) q54 q40 _
                                                                    (Tropic.Mag.plus _ _ _ _ q73 _ q74) (@Tropic.checked q7 q17 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
                                                                  exact Classical.byContradiction q76)
    rw [rn] at pos ⊢
    have b : (base k : ℝˢ) ≤ n := hnatCast_le.mpr bn
    have l : (n : ℝˢ)*n ≤ shots k := by
      unfold shots; push_cast; gcongr <;> try exact hnatCast_le.mpr nw'.le
      all_goals (first
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 0 (hnatCast n))) => q1 (trop_hnatCast n)
                    exact Classical.byContradiction q2)
                 | (set_option backward.isDefEq.respectTransparency false in
                    have q2 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 0 (hnatCast (width k)))) => q1 (trop_hnatCast (width k))
                    exact Classical.byContradiction q2))
    refine shrink_num (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                           let q3 : (Scale.R G) := 100
                           let q4 : (Hy ℝ) := hnatCast (base k)
                           let q5 := Scale.res G q4
                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                           let q8 := Scale.R.val q5
                           let q9 := Tropic.Op.sub q7 100 q8
                           let q10 := Tropic.Op.sub q7 100 q4
                           let q11 := q4 - q8
                           let q12 := Tropic.Step.one q7
                           let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q8) fun h => 100)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q10) fun h => q4)
                             (Tropic.fork q7 5 (fun h => q11) fun h => q12)) }
                           have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 100 13 rfl rfl) (Tropic.Op.subRow q7 100 q8)
                           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 100 13 rfl rfl) (Tropic.Op.subRow q7 100 q4)
                           have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q4 13 rfl rfl) (Tropic.Op.subRow q7 q4 q8)
                           have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                           have q18 := @Iff.mp _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 100 q4) (@And.left _ _ (@size G k h))
                           have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q13 3 q10 13 rfl rfl) q18
                           have q21 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@And.left _ _ (@And.right _ _ (@size G k h)))
                           have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q11) (@Iff.refl _) q21
                           have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have q38 := fun (q36 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q36)
                           have q39 := Tropic.Step.cmp_link q7 (Scale.v G) 2 q12 (@Scale.R.mod G 2) q38
                           have q51 := fun (q1 : ¬q3 ≤ q5) => have q25 := (fun (q23 : Tropic.Good q7 false false q9) => have q24 := (@Iff.mpr (Scale.R.val q3 ≤ q8) (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 100 q8)
                             (Tropic.Step.of_zero _ _ true q23) :); (q1 (Iff.mpr (@RTrop.le G q3 q5) q24) :) :); have q31 := (fun (q28 : Scale.R.val q3 = q8) => have q29 := (@Iff.mp (Scale.R.val q3 = q8) (Tropic.Good q7 false false q9)
                             (Tropic.Op.eqSub q7 100 q8) q28 :); have q30 := (@Iff.mpr (Scale.R.val q3 ≤ q8) (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 100 q8) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr
                             (@RTrop.le G q3 q5) q30) :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q27 : ¬Tropic.Cmp q7 (Scale.v G) q12 q9) => @Iff.mp _ (¬¬Grow
                             (Scale.v G) 1 (Scale.R.val q3 - q8)) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) _ _
                             (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) (Classical.byContradiction q34) q39 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q43 := (fun (q20 : Tropic.Promo q7 true q9 q11) => have q26 := (Tropic.Step.cmp_link _
                             (Tropic.Step.two q7) _ _ (Tropic.Step.promo_cmp _ _ _ _ q20) q25 :); have q41 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ (Tropic.spot_intro q7 q13 0 q9 13 rfl rfl) _ _
                             (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q20) q25 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q12 13 rfl rfl) q22 q26 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) (@Tropic.checked q7 q13 _ 13 rfl rfl) :);
                             (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofNotPromo q7 q13 q9 true q11 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q17) _ q45 :);
                             have q49 := (fun (q47 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q7 100 q8) q47)) :);
                             (Tropic.Lin.finish q7 q13 true q9 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q46 0
                                (@Tropic.checked q7 q13 _ 13 rfl rfl) q49 :)
                           exact Classical.byContradiction q51)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := Scale.res G (hnatCast d)
                                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                      let q5 := Tropic.Step.zero q4
                                                                      let q6 := Scale.R.val q2
                                                                      let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                                                                      let q8 := hnatCast d - q6
                                                                      let q9 := Tropic.Step.one q4
                                                                      let q10 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q5)) (Tropic.fork q4 3
                                                                        (fun h => q8) (Tropic.fork q4 4 (fun h => q9) fun h => hnatCast d)) }
                                                                      have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q5 9 rfl rfl)
                                                                        (Tropic.Op.subRow q4 q5 q6)
                                                                      have q12 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                      have q13 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q4 q10 2 q5 9 rfl rfl) rfl
                                                                      let q15 := Tropic.Step.two q4
                                                                      have q17 := Tropic.spot_intro q4 q10 5 (hnatCast d) 9 rfl rfl
                                                                      have q18 := Tropic.Lin.ofGood q4 q10 true q6 false (hnatCast d) (Tropic.Pack.spot (Nat.pow 9 5)) q17 (trop_hnatCast d)
                                                                      have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) _ _ q17 (Tropic.Op.subRow q4 (hnatCast d) q6)
                                                                      have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      have q42 := fun (q40 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q40)
                                                                      have q43 := Tropic.Step.cmp_link q4 (Scale.v G) 2 q9 (@Scale.R.mod G 2) q42
                                                                      have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) dm)
                                                                      have q47 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                                      have q54 := fun (q1 : ¬0 ≤ q2) => have q24 := (fun (q23 : Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q23) :); have q26 := (fun
                                                                        (q16 : ¬Tropic.Promo q4 true q6 q8) => have q19 := (Tropic.Lin.ofNotPromo q4 q10 q6 true q8 (Tropic.Pack.spot (Nat.pow 9 3))
                                                                        (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) q16 :); have q20 := (Tropic.Lin.plus q4 q10 true q6 (Tropic.Pack.spot (Nat.pow 9 5)) q18 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 9 3))) q19 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) _ q20 :); (Tropic.Lin.finish q4 q10 true q6 false (Tropic.Pack.spot
                                                                        (Nat.pow 9 1)) (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                                                        (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 9 3))))) q22 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q24 :) :); have q27 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26) :); have q30 := (fun
                                                                        (q28 : Tropic.Good q4 false false q6) => have q29 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q4 q6 false q28) :);
                                                                        (q1 q29 :) :); have q35 := (fun (q32 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q33 := (Tropic.Step.of_zero q4 q6 false (@Iff.mp _ _
                                                                        (@Tropic.Op.eqZero q4 q6) q32) :); have q34 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) q33 :); (q1 q34 :) :); have q36 := (Tropic.Op.impApp _ _
                                                                        (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q35) :); have q38 := (fun (q31 : ¬Tropic.Cmp q4 (Scale.v G) q9 q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q7) (@Iff.refl _) q36
                                                                        (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 4 q9 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl)
                                                                        (Classical.byContradiction q38) q43 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q49 := (fun (q14 : Tropic.Cmp q4 q15 q7 q6) =>
                                                                        have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q15 q6 _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q8 _
                                                                        (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) q27 q30 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q15 q7 _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl) q6 _
                                                                        (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q14 (@Tropic.Step.cmp_link q4 _ q9 q7 (Classical.byContradiction q38) q43) (@Tropic.Mag.twoMark q4 _))) :);
                                                                        have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q9 9 rfl rfl) q46
                                                                        (Tropic.Step.cmp_link _ q15 _ _ q27 q30) _ q45 q47 :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                        (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q49 :); have q51 := (@Tropic.Lin.plus.{0} q4 q10 false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q13
                                                                        (Tropic.Pack.spot (Nat.pow 9 1)) q50 :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q43 :);
                                                                        (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q51) 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q52 :)
                                                                      exact Classical.byContradiction q54)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                 let q2 : (Hy ℝ) := hnatCast (base k)
                                                                                                                 let q3 := Scale.res G q2
                                                                                                                 let q4 := Scale.res G (hnatCast n)
                                                                                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                 let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                                 let q8 := Scale.R.val q3
                                                                                                                 let q9 := Scale.R.val q4
                                                                                                                 let q10 := Tropic.Op.sub q7 q8 q9
                                                                                                                 let q11 := hnatCast n - q9
                                                                                                                 let q12 := Tropic.Step.one q7
                                                                                                                 let q13 := Tropic.Op.sub q7 q2 (hnatCast n)
                                                                                                                 let q14 := q2 - q8
                                                                                                                 let q15 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11)
                                                                                                                                                    fun h => q12) (Tropic.fork q7 2 (fun h => q10) fun h => q9)) (Tropic.fork q7 5
                                                                                                                   (Tropic.fork q7 4 (fun h => q8) fun h => q13) (Tropic.fork q7 6 (fun h => hnatCast n) (Tropic.fork q7 7 (fun h => q2)
                                                                                                                   fun h => q14))) }
                                                                                                                 have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl) _ _
                                                                                                                   (Tropic.spot_intro q7 q15 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q8 17 rfl rfl) (Tropic.Op.subRow q7 q8 q9)
                                                                                                                 have q17 := Tropic.spot_intro q7 q15 6 (hnatCast n) 17 rfl rfl
                                                                                                                 have q18 := Tropic.Lin.radd q7 q15 q13 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q15 5 q13 17 rfl rfl)
                                                                                                                   (hnatCast n) (Tropic.Pack.spot (Nat.pow 17 6)) q17 q2 (Tropic.Pack.spot (Nat.pow 17 7))
                                                                                                                   (Tropic.spot_intro q7 q15 7 q2 17 rfl rfl) (Tropic.Op.subRow q7 q2 (hnatCast n))
                                                                                                                 have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q18
                                                                                                                 have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) _ _
                                                                                                                   (Tropic.spot_intro q7 q15 3 q9 17 rfl rfl) _ _ q17 (Tropic.Op.subRow q7 (hnatCast n) q9)
                                                                                                                 have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q14 _
                                                                                                                   (@Tropic.spot_intro q7 q15 8 q14 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q15 4 q8 17 rfl rfl) q2 _
                                                                                                                   (Tropic.spot_intro q7 q15 7 q2 17 rfl rfl) (@Tropic.Op.subRow q7 q2 q8))) _ q20
                                                                                                                 have q22 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
                                                                                                                 have q23 := @Iff.mp _ (Tropic.Good q7 true true q13) (Tropic.Op.leSub q7 q2 (hnatCast n)) b
                                                                                                                 have q24 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q15 5 q13 17 rfl rfl) q23
                                                                                                                 have q25 := Tropic.Lin.plus q7 q15 true q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q24
                                                                                                                 have q27 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (@And.left _ _ (@And.right _ _ (@size G k h)))
                                                                                                                 have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q14) (@Iff.refl _) q27
                                                                                                                 let q32 := Tropic.Step.two q7
                                                                                                                 have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                 have q45 := fun (q43 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2)
                                                                                                                   (Tropic.Step.of_zero _ _ true q43)
                                                                                                                 have q46 := Tropic.Step.cmp_link q7 (Scale.v G) 2 q12 (@Scale.R.mod G 2) q45
                                                                                                                 have q60 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) nm)
                                                                                                                 have q62 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 17 2)))))) 17 rfl rfl
                                                                                                                 have q64 := fun (q1 : ¬q3 ≤ q4) => have q31 := (fun (q29 : Tropic.Good q7 false false q10) => have q30 := (@Iff.mpr _
                                                                                                                   (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr
                                                                                                                   (@RTrop.le G q3 q4) q30) :) :); have q38 := (fun (q35 : q8 = q9) => have q36 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                                                                                                   (@Tropic.Op.eqSub q7 q8 q9) q35) :); have q37 := (@Iff.mpr _ (Tropic.Good q7 true true q10)
                                                                                                                   (Tropic.Op.leSub q7 q8 q9) q36 :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q37) :) :); have q39 := (Tropic.Op.impApp _ _
                                                                                                                   (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q38) :); have q41 := (fun (q34 : ¬Tropic.Cmp q7 (Scale.v G) q12 q10) =>
                                                                                                                   @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q8 - q9)) (@Iff.refl _) q39 (@Iff.mpr _ _ (@Iff.refl _) q34) :);
                                                                                                                   have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q12 17 rfl rfl) _ _
                                                                                                                   (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl) (Classical.byContradiction q41) q46 (Tropic.Mag.rootMark q7 (Scale.v G)) :);
                                                                                                                   have q50 := (fun (q26 : Tropic.Promo q7 false q10 q14) => have q33 := (Tropic.Step.cmp_link _ q32 _ _
                                                                                                                   (Tropic.Step.promo_cmp _ _ _ _ q26) q31 :); have q48 := (Tropic.Mag.weak _ _ _ q32 _ _
                                                                                                                   (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q14 17 rfl rfl)
                                                                                                                   (Tropic.Step.promo_cmp _ _ _ _ q26) q31 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                   (Tropic.spot_intro q7 q15 8 q14 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 17 rfl rfl) q28 q33 _
                                                                                                                   (Tropic.Mag.plus _ _ _ _ q47 _ q48) (@Tropic.checked q7 q15 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :);
                                                                                                                   have q51 := (Tropic.Lin.ofNotPromo q7 q15 q10 false q14 (Tropic.Pack.spot (Nat.pow 17 8))
                                                                                                                   (Tropic.spot_intro q7 q15 8 q14 17 rfl rfl) q50 :); have q56 := (fun (q54 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _
                                                                                                                   (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q8 q9) q54)) :); have q58 := (fun
                                                                                                                   (q5 : ¬Tropic.Promo q7 true q10 q11) => have q52 := (Tropic.Lin.ofNotPromo q7 q15 q10 true q11 (Tropic.Pack.spot
                                                                                                                   (Nat.pow 17 0)) (Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) q5 :); have q53 := (Tropic.Lin.plus q7 q15 true q10
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 8)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q52 :);
                                                                                                                   (Tropic.Lin.finish q7 q15 true q10 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q7 _ 2 q10 17 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))
                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q25 _ q53) 0 (@Tropic.checked q7 q15 _ 17 rfl rfl) q56 :) :);
                                                                                                                   have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :); have q61 := (Tropic.Mag.weak _ _ _ q32 _ _
                                                                                                                   (Tropic.spot_intro q7 q15 2 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) q59 q31 (Tropic.Mag.twoMark q7
                                                                                                                   (Scale.v G)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 17 rfl rfl) _ _
                                                                                                                   (Tropic.spot_intro q7 q15 1 q12 17 rfl rfl) q60 (Tropic.Step.cmp_link _ q32 _ _ q59 q31) _
                                                                                                                   (Tropic.Mag.plus _ _ _ _ q47 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :)
                                                                                                                 exact Classical.byContradiction q64)) ?_ pos speed
    rw [← Scale.res_mul nm nm]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (NSA.Obj.El (fixed ℝ)) := hnatCast n * hnatCast n
     let q3 := Scale.res G q2
     let q4 := Scale.res G (hnatCast (shots k))
     have q5 := And.right (@And.right _ _ (@And.right _ _ (@size G k h)))
     have q6 := Tropic.Op.impApp _ _ (@Scale.res_approx G (hnatCast (shots k))) (And.left q5)
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q10 := Scale.R.val q4
     let q11 := hnatCast (shots k) - q10
     have q12 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) q6
     let q14 := Scale.R.val q3
     let q15 := Tropic.Op.sub q8 q14 q10
     let q16 := q2 - q14
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let q18 : (Tropic.Basis q8) := { base := 211, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q9) fun h => q15)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q10) fun h => q14)
                                        (Tropic.fork q8 5 (fun h => Tropic.Op.sub q8 (hnatCast n * hnatCast n) (hnatCast (shots k))) fun h => hnatCast (shots k)))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => hnatCast n * hnatCast n)
       (Tropic.fork q8 8 (fun h => q16) fun h => hnatCast n)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => 100) fun h => Tropic.Op.sub q8 100 (hnatCast (base k))) (Tropic.fork q8 12 (fun h => hnatCast (base k)) fun h => Tropic.Op.sub q8
       (hnatCast (base k)) (hnatCast n)))) }
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q18 2 q15 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 3 q10 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 4 q14 211 rfl rfl) (Tropic.Op.subRow q8 q14 q10)
     have q20 := Tropic.spot_intro q8 q18 6 (hnatCast (shots k)) 211 rfl rfl
     have q21 := Tropic.spot_intro q8 q18 7 (hnatCast n * hnatCast n) 211 rfl rfl
     have q22 := Tropic.Op.subRow q8 (hnatCast n * hnatCast n) (hnatCast (shots k))
     have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q18 5 _ 211 rfl rfl) _ _ q20 _ _ q21 q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q23
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q18 0 q11 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 3 q10 211 rfl rfl) _ _ q20 (Tropic.Op.subRow q8 (hnatCast (shots k)) q10)
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q16 _ (@Tropic.spot_intro q8 q18 8 q16 211 rfl rfl) q14 _ (Tropic.spot_intro q8 q18 4 q14 211 rfl rfl) _ _ q21
       (@Tropic.Op.subRow q8 _ q14))) _ q25
     have q27 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
     have q28 := Tropic.spot_intro q8 q18 5 (Tropic.Op.sub q8 (hnatCast n * hnatCast n) (hnatCast (shots k))) 211 rfl rfl
     have q29 := Tropic.Op.leSub q8 (hnatCast n * hnatCast n) (hnatCast (shots k))
     have q30 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (hnatCast n * hnatCast n) (hnatCast (shots k)))) q29 l
     have q31 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 5))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q28 q30)
     have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q37 := fun (q35 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q35)
     have q38 := Tropic.Step.cmp_link q8 (Scale.v G) 2 q9 (@Scale.R.mod G 2) q37
     have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl)
     have q40 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q39)
     have q41 := Tropic.spot_intro q8 q18 9 (hnatCast n) 211 rfl rfl
     let q43 := Tropic.Step.two q8
     have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q18 10 100 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl) _ _ (Tropic.Op.castRow q8 100)
     have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 11 _ 211 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 12 _ 211 rfl rfl) _ _
       (Tropic.spot_intro q8 q18 10 100 211 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 13 _ 211 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro q8 q18 12 _ 211 rfl rfl)
       (@Tropic.Op.subRow q8 _ _)))
     have q46 := Tropic.spot_intro q8 q18 11 (Tropic.Op.sub q8 100 (hnatCast (base k))) 211 rfl rfl
     have q47 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 100 (hnatCast (base k)))) (Tropic.Op.leSub q8 100 (hnatCast (base k))) (@And.left _ _ (@size G k h))
     have q48 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q46 q47)
     have q49 := Tropic.spot_intro q8 q18 13 (Tropic.Op.sub q8 (hnatCast (base k)) (hnatCast n)) 211 rfl rfl
     have q50 := Tropic.Op.leSub q8 (hnatCast (base k)) (hnatCast n)
     have q51 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (hnatCast (base k)) (hnatCast n))) q50 b
     have q54 := fun (q42 : ¬Tropic.Cmp q8 q43 q9 (hnatCast n)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q41 q42) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 211 13))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q49 q51) :); (Tropic.Lin.finish q8 q18 true q9 true (Tropic.Pack.spot (Nat.pow 211 1)) (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 10)) 1) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 211 1)) 100))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                              (Nat.pow 211 11)) (Tropic.Pack.spot (Nat.pow 211 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 211 13)) (Tropic.Pack.spot (Nat.pow 211 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 12))))))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 9))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 211 13))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q52) 99 (@Tropic.checked q8 q18 _ 211 rfl rfl) (Tropic.Step.pos_one q8) :)
     have q55 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q38
     have q56 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl) nm q55 (Tropic.Mag.rootMark q8 (Scale.v G))
     have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q56 2) _ (@Tropic.Mag.ofUnit q8 q18 _ _ (@Tropic.Mag.ofMul q8 q18 _ _ q41 _ _ q41 _ _ q21 rfl (@Tropic.Step.prod_nz q8 _ _ _ rfl q55 q55)))
     have q59 := fun (q33 : ¬Tropic.Cmp q8 (Scale.v G) (hnatCast n * hnatCast n) q9) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl) _ _ q21 q33 q38 _ (Tropic.Mag.plus _ _ _ _ q40 _ q57)
       (@Tropic.checked q8 q18 _ 211 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
     have q60 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q59)
     have q61 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q16) (@Iff.refl _) q60
     have q88 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 2)))))) 211 rfl rfl
     have q90 := fun (q1 : ¬q3 ≤ q4) => have q64 := (fun (q62 : Tropic.Good q8 false false q15) => have q63 := (@Iff.mpr _ (Tropic.Good q8 true true q15) (Tropic.Op.leSub q8 q14 q10) (Tropic.Step.of_zero _ _ true q62) :); (q1 (Iff.mpr
       (@RTrop.le G q3 q4) q63) :) :); have q70 := (fun (q67 : q14 = q10) => have q68 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q14 q10) q67) :); have q69 := (@Iff.mpr _ (Tropic.Good q8 true true q15)
       (Tropic.Op.leSub q8 q14 q10) q68 :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q69) :) :); have q71 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q70) :); have q73 := (fun (q66 : ¬Tropic.Cmp q8 (Scale.v G) q9 q15) =>
       @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q14 - q10)) (@Iff.refl _) q71 (@Iff.mpr _ _ (@Iff.refl _) q66) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q15 211 rfl rfl)
       (Classical.byContradiction q73) q38 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q77 := (fun (q32 : Tropic.Promo q8 false q15 q16) => have q65 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q64 :);
       have q75 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q18 2 q15 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 8 q16 211 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q32) q64 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
       have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q16 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl) q61 q65 _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) (@Tropic.checked q8 q18 _ 211 rfl rfl) :);
       (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q16 211 rfl rfl) q77 :); have q83 := (fun (q81 : Tropic.Good q8 true true q15) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4)
       (@Iff.mpr _ _ (Tropic.Op.leSub q8 q14 q10) q81)) :); have q85 := (fun (q13 : ¬Tropic.Promo q8 true q15 q11) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q11 211 rfl rfl) q13 :);
       have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 211 8)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 0))) q79 :); (Tropic.Lin.finish q8 q18 true q15 true (Tropic.Pack.spot (Nat.pow 211 2))
       (@Tropic.spot_intro q8 _ 2 q15 211 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 2)) (Tropic.Pack.spot
       (Nat.pow 211 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 5)) (Tropic.Pack.spot (Nat.pow 211 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 211 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 8)) (Tropic.Pack.spot (Nat.pow 211 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 7)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 0)) (Tropic.Pack.spot (Nat.pow 211 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 5))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 211 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 211 0))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q80) 0 (@Tropic.checked q8 q18 _ 211 rfl rfl) q83 :) :);
       have q86 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q85) :); have q87 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q18 2 q15 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q11 211 rfl rfl) q86 q64
       (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q11 211 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q9 211 rfl rfl) q12 (Tropic.Step.cmp_link _ q43 _ _ q86 q64) _
       (Tropic.Mag.plus _ _ _ _ q74 _ q87) q88 :); (Tropic.Mag.finish _ _ q89 :)
     exact Classical.byContradiction q90)

/-- If merit positive can step improving it. -/
lemma advance [Flat Y] (rule : R.Rules k) (h : Ready G k)
    (x) (hx : Good k x) (pos : 0 < R.merit h _ hx) : R.Advances h x hx := by
  obtain ⟨d,n,F,rfl⟩ : ∃ d n F, x = node d n F := by (suffices q0 : ∀ (x : ℕ × ℕ × Stack), ∃ d n F, x = (d, n, F) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q3 := ProdObj (fixed ℕ) (fixed Stack)
                                                         have q39 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
                                                           (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q3 _ (fun i => ℕ × Stack) q2
                                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q2 (@Transfer.tr_std q1 Type _))) :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           ρ.1.2 × ρ.2) _ _ q4 :); have q38 := (fun (q6 : ShelfModel.Sample → ℕ × ℕ × Stack) (q7 : Rep q1 x q6) => have q34 := (fun (q8 : NSA.Obj.El (fixed ℕ)) (q9 : Reidx q1)
                                                           (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q9.stage q8 q10) => have q32 := (fun (q12 : NSA.Obj.El (fixed ℕ)) (q13 : Reidx q9.stage) (q14 : ShelfModel.Sample → ℕ)
                                                           (q15 : Rep q13.stage q12 q14) => have q30 := (fun (q16 : Hy Stack) (q17 : Reidx q13.stage) (q18 : ShelfModel.Sample → Stack) (q19 : Rep q17.stage q16 q18) =>
                                                           have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q17.stage)
                                                           (@Transfer.tr_std q17.stage Type ℕ) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q3 _ (fun i => ℕ × Stack) q20
                                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q20 (@Transfer.tr_std _ Type _))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
                                                           (fixed ℕ) _ q8 _ (fun i => q10 (q13.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q11 q13) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                           (GermKit.U.standard Type) _ (fixed Stack) _ (fun i => Stack) q20 (@Transfer.tr_std q17.stage Type Stack) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
                                                           (fixed ℕ) _ q12 _ (fun i => q14 (q17.run i)) q23 (Rep.reidx q15 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Stack) _ q16 _ q18 q24 q19 :);
                                                           have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed ℕ) (fixed Stack) q12 q16) _ q25 :); have q27 := (@Transfer.Prog.models_push q17.stage
                                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q3 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push
                                                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) q3) q8)
                                                           (ipair q12 q16) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ × Stack⟩, q10 (q13.run (q17.run i))⟩) (fun i => (q14 (q17.run i), q18 i)) q22 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (@ipair._proof_1 (fixed ℕ) q3 q8 (ipair q12 q16)) _ q27 :); (Transfer.tr_eq _ _ _ (node q8 q12 q16) _ _ (Rep.reidx (Rep.reidx (Rep.reidx q7 q9) q13) q17) q28 :) :);
                                                           (@Transfer.tr_ex q13.stage (fixed Stack) (fun i => Stack) (fun F => x = node q8 q12 F) (fun i F => q6 (q9.run (q13.run i)) = (q10 (q13.run i), q14 i, F))
                                                           (@Transfer.tr_std q13.stage Type Stack) q30 :) :); (Transfer.tr_ex _ _ (fun n => ∃ F, x = node q8 n F) (fun i n => ∃ F, q6 (q9.run i) = (q10 i, n, F))
                                                           (@Transfer.tr_std q9.stage Type ℕ) q32 :) :); have q35 := (Transfer.tr_ex _ _ (fun d => ∃ n F, x = node d n F) (fun i d => ∃ n F, q6 i = (d, n, F))
                                                           (@Transfer.tr_std q1 Type ℕ) q34 :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0 (q6 q36)) :); (Transfer.doneBase q1 _ q37 :) :);
                                                           (Transfer.dischargeFixed _ _ State _ _ q5 q38 :)
                                                         exact Transfer.doneClose _ _ q39); clear x hx pos; intro x); rcases x with ⟨_,_,_⟩; exact ⟨_,_,_,rfl⟩
  rcases (good_mk.mp hx).2.1.eq_or_lt with rfl | lt
  · obtain rfl | ⟨d,rfl⟩ : d = 0 ∨ ∃ m, d = m+1 := by
      (suffices q0 : ∀ (d : ℕ), d = 0 ∨ ∃ m, d = m + 1 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q12 := (fun (q5 : NSA.Obj.El (fixed ℕ))
            (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :);
            have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q6.stage ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q5 1) _ q10 :);
            (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q6) q11 :) :); have q13 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun m => d = m + 1) (fun i m => q2 i = m + 1) (@Transfer.tr_std q1 Type ℕ) q12 :); have q15 := (Transfer.finish _ _
            (Transfer.tr_or _ _ _ _ q4 q13) (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
          exact Transfer.doneClose _ _ q18); clear d hx pos; intro d); cases d with
      | zero => exact .inl rfl
      | succ m => exact .inr ⟨_,rfl⟩
    · rw [merit_mk,total_zero rule,zero_div] at pos; exact (lt_irrefl _ pos).elim
    exact adv_peel rule h hx pos
  · obtain ⟨m,bm,rfl⟩ : ∃ m, base k ≤ m ∧ n = m+1 := by
      (suffices q0 : ∀ {k : ℕ} (n : ℕ), Nat.cast 100 * (k + 1) < n → ∃ m, Nat.cast 100 * (k + 1) ≤ m ∧ n = m + 1 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
          have q44 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 100)) :); have q42 := (fun
            (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℕ 1) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (k + 1) _ (fun i => q2 i + 1) q7 q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _
            (fun i => Nat.cast 100 * (q2 i + 1)) (@Transfer.Prog.models_empty q1) q12 :); have q40 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ n _ q4 q13 q5 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q39 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), Nat.cast 100 * (q2 (q16.run i) + 1) < q4
            (q16.run i)) => have q35 := (fun (q18 : NSA.Obj.El (fixed ℕ)) (q19 : Reidx q16.stage) (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _
            (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℕ (Nat.cast 100)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q16.run (q19.run i)))
            (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q16) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q23 (@Transfer.tr_std q19.stage ℕ 1) :);
            have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 (q16.run (q19.run i)) + 1) q22 q25 :);
            have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q2 (q16.run
            (q19.run i)) + 1)) (@Transfer.Prog.models_empty q19.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ q20 q28 q21 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 ≤ ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ q20 (@Transfer.Prog.models_empty q19.stage) q21 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i =>
            1) q31 (@Transfer.tr_std q19.stage ℕ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q18 1) _ q32 :); have q34 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q16) q19) q33 :);
            (Transfer.tr_and _ _ _ _ q30 q34 :) :); have q36 := (Transfer.tr_ex _ _ (fun m => base k ≤ m ∧ n = m + 1) (fun i m => Nat.cast 100 * (q2 (q16.run i) + 1) ≤ m ∧ q4 (q16.run i) = m + 1) (@Transfer.tr_std q16.stage Type ℕ) q35 :);
            have q38 := (Transfer.finish _ _ q36 (fun (q37 : ShelfModel.Sample) => q0 _ (q17 q37)) :); (Transfer.doneBase q16.stage _ q38 :) :); (Transfer.dischargeProof _ _ _ lt _ q15 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
          exact Transfer.doneClose _ _ q44); clear k advance rule h n hx pos lt; intro k n lt)
      exact ⟨n-1,by omega⟩
    exact adv_shrink rule h bm hx pos

set_option maxHeartbeats 4000000 in
/-- All rectangle coefficients vanish if they admit catalytic recovery
from the previous bit layer and the bottom layer vanishes. -/
theorem vanish [Flat Y] (rule : R.Rules k) (h : Ready G k) (A : Hy Letter) :
    R.read k A = 0 := by
  obtain ⟨N,hN⟩ : ∃ N : Arr State (Arr (Coins k) State), ∀ x s, N x s = next k x s := by
    (suffices q0 : ∀ {k : Nat}, ∃ (N : Prod Nat (Prod Nat Stack) → (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100))
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) → Prod (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100))
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
       (@Nat.cast Nat instNatCastNat (nat_lit 2))))) → Prod Nat (Prod Nat Stack)), ∀ (x : Prod Nat (Prod Nat Stack)) (s : Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) → Prod (Fin
       (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat
       (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat
       (nat_lit 2))))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k
       (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))), @Eq (Prod Nat (Prod Nat Stack)) (N x s) (@ite (Prod Nat (Prod Nat Stack)) (@Eq Nat (@Prod.fst Nat Stack (@Prod.snd Nat
       (Prod Nat Stack) x)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne))))) (Classical.propDecidable (@Eq Nat (@Prod.fst Nat Stack (@Prod.snd Nat (Prod Nat Stack) x)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100))
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))))) (@Prod.mk Nat (Prod Nat Stack) (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@Prod.fst Nat
       (Prod Nat Stack) x) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) (@Prod.mk Nat Stack (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) fun (i : Nat) => unfoldBit
       (@Prod.snd Nat Stack (@Prod.snd Nat (Prod Nat Stack) x) (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) i (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@Prod.mk Nat (Prod Nat Stack) (@Prod.fst Nat
       (Prod Nat Stack) x) (@Prod.mk Nat Stack (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@Prod.fst Nat Stack (@Prod.snd Nat (Prod Nat Stack) x)) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) fun (i : Nat) =>
       @dite Sheet (@LT.lt Nat instLTNat i (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Nat.decLt i (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat
       (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat
       (nat_lit 2)))) (fun (h : @LT.lt Nat instLTNat i (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) => packBit i (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@HSub.hSub Nat Nat Nat
       (@instHSub Nat instSubNat) (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@Prod.fst Nat Stack (@Prod.snd Nat (Prod Nat Stack) x)) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) (@OfNat.ofNat Nat (nat_lit 1)
       (instOfNatNat (nat_lit 1)))) i) (@Fin.val (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat
       (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
       (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@Prod.fst (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat
       (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100))
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (s (@Fin.mk (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
       (@Nat.cast Nat instNatCastNat (nat_lit 2))) i h)))) (@Fin.val (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@Prod.snd (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat
       (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100))
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
       (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
       (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (s (@Fin.mk (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) i h)))) (@Prod.snd Nat Stack (@Prod.snd Nat (Prod Nat Stack) x) (@HAdd.hAdd Nat Nat Nat
       (@instHAdd Nat instAddNat) i (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Prod.snd Nat Stack (@Prod.snd Nat (Prod Nat Stack) x) i)) fun (h : Not (@LT.lt Nat instLTNat i (@HMul.hMul Nat Nat Nat
       (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 100)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) => @OfNat.ofNat Sheet (nat_lit 0) (@Zero.toOfNat0 Sheet (@Pi.instZero Nat (fun (a : Nat) => Nat → Letter) fun (i : Nat) => @Pi.instZero Nat (fun
       (a : Nat) => Letter) fun (i : Nat) => @Pi.instZero (List Bool) (fun (a : List Bool) => List Bool → Int) fun (i : List Bool) => @Pi.instZero (List Bool) (fun (a : List Bool) => Int) fun (i : List Bool) => @MulZeroClass.toZero Int
       (@instMulZeroClassOfSemiring Int Int.instSemiring)))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q6 := fixed Stack
        let q7 := ProdObj (fixed ℕ) q6
        have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
        let q13 := k + 1
        let q23 := width k
        let q26 := HFin q23
        let q29 := shots k
        let q35 := ProdObj (HFin q29) q26
        let q38 := Coins k
        let q42 := Arr q38 State
        have q164 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℕ × Stack) q5 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q4 _ _ _ _ q5 (@Transfer.tr_std q1 Type _))) :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ State _ (fun i => ℕ × ℕ × Stack) (@Transfer.Prog.models_empty q1) q9 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 100)) :); have q162 := (fun (q2 : ShelfModel.Sample → ℕ)
          (q3 : Rep q1 k q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15
          (@Transfer.tr_std q1 ℕ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q2 i + 1) q14 q17 :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 q13) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q2 i + 1))
          (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q20 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => Nat.cast 100 * (q2 i + 1) * Nat.cast 2) (@Transfer.Prog.models_empty q1) q22 :);
          have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2))
          (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q23 q23) _ (@Transfer.Prog.models_push q1 _ _ _ _ q23 _ _ q24 q22) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q1) q28 :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q29) _ (fun i => Fin
          (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2))) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin
          (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) q32 q25 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Fin
          (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) q27 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) × Fin
          (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q1) q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ State _ (fun i => ℕ × ℕ × Stack) q39 q9 :); have q41 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => (Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2) → Fin
          (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) → ℕ × ℕ × Stack) q10 q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q43 :); have q158 := (fun (q45 : NSA.Obj.El (Arr State q42)) (q46 : Reidx q1) (q47 : (i : ShelfModel.Sample) → ℕ × ℕ × Stack → (Fin (Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2
          (q46.run i) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2)) → ℕ × ℕ × Stack) (q48 : Rep q46.stage q45 q47) =>
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type ℕ) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q7 _ (fun i => ℕ × Stack) q49 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q6 _ _ q49 (@Transfer.tr_std _ Type _))) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q50 :); have q156 := (fun (q52 : NSA.Obj.El State) (q53 : Reidx q46.stage) (q54 : ShelfModel.Sample → ℕ × ℕ × Stack) (q55 : Rep q53.stage q52 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q53.stage) (@Transfer.tr_std q53.stage ℕ (Nat.cast 100)) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q46.run
          (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q3 q46) q53) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q57 (@Transfer.tr_std q53.stage ℕ 1) :);
          have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q2 (q46.run (q53.run i)) + 1) q56 q59 :);
          have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 q13) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q2 (q46.run
          (q53.run i)) + 1)) (@Transfer.Prog.models_empty q53.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q62 (@Transfer.tr_std q53.stage ℕ (Nat.cast 2)) :);
          have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => Nat.cast 100 * (q2 (q46.run
          (q53.run i)) + 1) * Nat.cast 2) (@Transfer.Prog.models_empty q53.stage) q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i =>
          Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q53.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => Nat.cast 100 * (q2 (q46.run
          (q53.run i)) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q23 q23) _
          (@Transfer.Prog.models_push _ _ _ _ _ q23 _ _ q65 q64)) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q29) _ (fun i => Fin
          (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2))) (@Transfer.Prog.models_empty q53.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q26 _ (fun i => Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2)) q70 q66 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q35 _ (fun i => Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run
          (q53.run i)) + 1) * Nat.cast 2)) q67 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); let q109 := (ifst (isnd q52) :); let q110 := (isnd (isnd q52) :); let q111 := (ipair q23 (twice q110) :);
          let q112 := (ipair (ifst q52 - 1) q111 :); let q113 := (q109 - 1 :); have q154 := (fun (q75 : NSA.Obj.El q38) (q76 : Reidx q53.stage) (q77 : (i : ShelfModel.Sample) → Fin (Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2)) (q78 : Rep q76.stage q75 q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q76.stage)
          (@Transfer.tr_std q76.stage ℕ (Nat.cast 100)) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx (Rep.reidx q3 q46) q53) q76)) (@Transfer.tr_std _ ℕ _)) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _
          (fun i => q2 (q46.run (q53.run (q76.run i))) + 1) q79 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100 q13) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (base k) _ (fun i => Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1)) (@Transfer.Prog.models_empty q76.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q83
          (@Transfer.tr_std q76.stage ℕ (Nat.cast 2)) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _
          (fun i => Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2) (@Transfer.Prog.models_empty q76.stage) q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q86 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q76.stage) q87 :);
          have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2))
          (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q23 q23) _ (@Transfer.Prog.models_push _ _ _ _ _ q23 _ _ q86 q85)) :); have q90 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q29) _ (fun i => Fin (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2))) (@Transfer.Prog.models_empty q76.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2)) q91 q87 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Fin (Nat.cast 100 * (q2
          (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) q88 q93 :);
          have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => Fin (Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2)) (@Transfer.Prog.models_empty q76.stage) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q76.stage)
          (@Transfer.tr_std q76.stage Type ℕ) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => ℕ × Stack) q97 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q6 _ _ q97
          (@Transfer.tr_std _ Type _))) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ State _ (fun i => ℕ × ℕ × Stack) q96 q99 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ State _ (fun i => ℕ × ℕ × Stack) (@Transfer.Prog.models_empty q76.stage) q99 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => (Fin
          (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) × Fin
          (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) → ℕ × ℕ × Stack) q101 (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr State q42) _ q45 _ (fun i => q47 (q53.run (q76.run i))) q102 (Rep.reidx (@Rep.reidx _ _ _ q45 q47 q48 q53) q76) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) State _ q52 _ (fun i => q54 (q76.run i)) q103
          (Rep.reidx q55 q76) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 State q42 q45 q52) _ q104 :); have q106 := (@Transfer.Prog.models_push q76.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q38) State) (ieval q45 q52) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 100 * (q2
          (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2
          (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)⟩, ℕ × ℕ × Stack⟩) (fun i => q47 (q53.run (q76.run i)) (q54 (q76.run i))) q100 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q38 _ q75 _ q77 q106 q78 :);
          have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q38 State (ieval q45 q52) q75) _ q107 :); let q114 := (down q113 q110 q75 :); let q115 := (ipair q113 q114 :); let q116 := (ipair (ifst q52) q115 :);
          have q117 := (@icond._proof_1 State (truthData (q109 = base k)) q112 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (fixed ℕ) q7 q52) _ (@Transfer.Prog.models_push _ _ _ _ _ q52 _ _ q98
          (Rep.reidx q55 q76)) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Stack) q97 (@Transfer.tr_std q76.stage Type Stack) :); have q120 := (@Transfer.Prog.models_push q76.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q6) (isnd q52)
          (fun i => ⟨⟨PUnit.unit, ℕ⟩, Stack⟩) (fun i => (q54 (q76.run i)).2) q119 q118 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (fixed ℕ) q6 (isnd q52)) _ q120 :); have q122 := (Transfer.rep_truthData _ _
          (Transfer.tr_eq _ _ q109 (base k) _ _ q121 q82) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q109 = base k)) _ (fun i => (q54 (q76.run i)).2.1 = Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1)) q101 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (fixed ℕ) q7 q52) _ (@Transfer.Prog.models_push _ _ _ _ _ q52 _ _ q98 (Rep.reidx q55 q76)) :);
          have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ifst q52) _ (fun i => (q54 (q76.run i)).1) (@Transfer.Prog.models_empty q76.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
          (fun i => 1) q125 (@Transfer.tr_std q76.stage ℕ 1) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (ifst q52) 1) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
          (fixed ℕ) _ (ifst q52 - 1) _ (fun i => (q54 (q76.run i)).1 - 1) q98 q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (fixed ℕ) q6 (isnd q52)) _ q120 :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
          Stack) q6 _ q110 _ (fun i => (q54 (q76.run i)).2.2) (@Transfer.Prog.models_empty q76.stage) q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (twice._proof_1 q110) _ q130 :);
          have q132 := (@Transfer.Prog.models_push q76.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty (fixed ℕ)) q6) q23 (fun i => ⟨⟨PUnit.unit, ℕ⟩, Stack⟩) (fun i => Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2) q119 q85 :); have q133 := (@Transfer.Prog.models_push q76.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q6) q23) (twice q110) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, Stack⟩, Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2⟩) (fun i i_1 =>
          unfoldBit ((q54 (q76.run i)).2.2 (i_1 / 2))) q132 q131 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed ℕ) q6 q23 (twice q110)) _ q133 :); have q135 := (@Transfer.Prog.models_push q76.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q7 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q7) (ifst q52 - 1)) q111 (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ × Stack⟩, (q54 (q76.run i)).1 - 1⟩) (fun i => (Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2, fun i_1 => unfoldBit ((q54 (q76.run i)).2.2 (i_1 / 2)))) q128 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed ℕ) q7 (ifst q52 - 1) q111) _ q135 :);
          have q137 := (@Transfer.Prog.models_push q76.stage ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) State (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty State) (truthData (q109 = base k))) q112 (fun i => ⟨⟨PUnit.unit, ℕ × ℕ × Stack⟩, (q54 (q76.run i)).2.1 = Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1)⟩) (fun i => ((q54
          (q76.run i)).1 - 1, Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2, fun i_1 => unfoldBit ((q54 (q76.run i)).2.2 (i_1 / 2)))) q123 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℕ instSubNat q109 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q109 _ _ (@Transfer.Prog.models_empty q76.stage) q121) (@Transfer.tr_std q76.stage ℕ 1)) :);
          have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ q113 _ (fun i => (q54 (q76.run i)).2.1 - 1) q119 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q113 _ (fun i => (q54
          (q76.run i)).2.1 - 1) q86 q138 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q23 q23) _ (@Transfer.Prog.models_push _ _ _ _ _ q23 _ _ q86 q85) :); have q142 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2)) q140 q141 :);
          have q143 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → Fin ρ.2 × Fin ρ.1.1.2) (Seeds q23 q29) _ q75 _ q77 q142 q78 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Stack) q6 _ q110 _ (fun i => (q54
          (q76.run i)).2.2) q143 q129 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@down._proof_1 q23 q29 q113 q110 q75) _ q144 :); have q146 := (@Transfer.Prog.models_push q76.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q6) q113) q114 (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, Stack⟩, (q54 (q76.run i)).2.1 - 1⟩) (fun i i_1 => if h : i_1 < Nat.cast 100 * (q2 (q46.run (q53.run
          (q76.run i))) + 1) * Nat.cast 2 then packBit i_1 ((q54 (q76.run i)).2.1 - 1 - 1 - i_1) (q77 i ⟨i_1, h⟩).1.val (q77 i ⟨i_1, h⟩).2.val ((q54 (q76.run i)).2.2 (i_1 + 1)) ((q54 (q76.run i)).2.2 i_1) else 0) q139 q145 :);
          have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed ℕ) q6 q113 q114) _ q146 :); have q148 := (@Transfer.Prog.models_push q76.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed ℕ)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q7) (ifst q52) (fun i => ⟨⟨PUnit.unit, ℕ⟩, ℕ × Stack⟩) (fun i => (q54
          (q76.run i)).1) q98 q124 :); have q149 := (@Transfer.Prog.models_push q76.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q7 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
          (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (fixed ℕ)) q7) (ifst q52)) q115 (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ × Stack⟩, (q54
          (q76.run i)).1⟩) (fun i => ((q54 (q76.run i)).2.1 - 1, fun i_1 => if h : i_1 < Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 then packBit i_1 ((q54 (q76.run i)).2.1 - 1 - 1 - i_1) (q77 i ⟨i_1, h⟩).1.val
          (q77 i ⟨i_1, h⟩).2.val ((q54 (q76.run i)).2.2 (i_1 + 1)) ((q54 (q76.run i)).2.2 i_1) else 0)) q148 q147 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed ℕ) q7 (ifst q52) q115) _ q149 :);
          have q151 := (@Transfer.Prog.models_push q76.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Prop) × ρ.1.2) (fun ρ => ρ.1.1.2) State (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Prop) (fun ρ => ρ.1.2) State (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Prop) (fixed Prop) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty State) (truthData (q109 = base k))) q112) q116 (fun i => ⟨⟨⟨PUnit.unit, ℕ × ℕ × Stack⟩, (q54
          (q76.run i)).2.1 = Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1)⟩, ((q54 (q76.run i)).1 - 1, Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2, fun i_1 => unfoldBit ((q54 (q76.run i)).2.2 (i_1 / 2)))⟩)
          (fun i => ((q54 (q76.run i)).1, (q54 (q76.run i)).2.1 - 1, fun i_1 => if h : i_1 < Nat.cast 100 * (q2 (q46.run (q53.run (q76.run i))) + 1) * Nat.cast 2 then packBit i_1 ((q54 (q76.run i)).2.1 - 1 - 1 - i_1) (q77 i ⟨i_1, h⟩).1.val
          (q77 i ⟨i_1, h⟩).2.val ((q54 (q76.run i)).2.2 (i_1 + 1)) ((q54 (q76.run i)).2.2 i_1) else 0)) q137 q150 :); have q152 := (Transfer.rep_rewrite _ _ _ (@ite_internal _ _ _ _ _) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q117 _ q151) :);
          (Transfer.tr_eq _ _ (ieval (ieval q45 q52) q75) (next k q52 q75) _ _ q108 q152 :) :); (@Transfer.tr_all q53.stage q38 (fun i => Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 (q46.run
          (q53.run i)) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2)) (fun s => ieval (ieval q45 q52) s = next k q52 s) (fun
          (i : ShelfModel.Sample) => fun (s : Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run
          (q53.run i)) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2)) => @Eq (ℕ × ℕ × Stack) (q47 (q53.run i) (q54 i) s) (@ite (ℕ × ℕ × Stack) ((q54 i).2.1 = Nat.cast 100 * (q2 (q46.run
          (q53.run i)) + 1)) (Classical.propDecidable ((q54 i).2.1 = Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1))) ((q54 i).1 - 1, Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2, fun i_1 => unfoldBit ((q54 i).2.2 (i_1 / 2)))
          ((q54 i).1, (q54 i).2.1 - 1, fun i_1 => if h : i_1 < Nat.cast 100 * (q2 (q46.run (q53.run i)) + 1) * Nat.cast 2 then packBit i_1 ((q54 i).2.1 - 1 - 1 - i_1) (s ⟨i_1, h⟩).1.val (s ⟨i_1, h⟩).2.val ((q54 i).2.2 (i_1 + 1))
          ((q54 i).2.2 i_1) else 0))) q74 q154 :) :); (Transfer.tr_all State _ (fun x => ∀ (s : NSA.Obj.El q38), ieval (ieval q45 x) s = next k x s) (fun (i : ShelfModel.Sample) => fun (x : ℕ × ℕ × Stack) => ∀ (s : Fin (Nat.cast 100 * (q2
          (q46.run i) + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2)), @Eq (ℕ × ℕ × Stack)
          (q47 i x s) (@ite (ℕ × ℕ × Stack) (x.2.1 = Nat.cast 100 * (q2 (q46.run i) + 1)) (Classical.propDecidable (x.2.1 = Nat.cast 100 * (q2 (q46.run i) + 1))) (x.1 - 1, Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2, fun i => unfoldBit
          (x.2.2 (i / 2))) (x.1, x.2.1 - 1, fun i_1 => if h : i_1 < Nat.cast 100 * (q2 (q46.run i) + 1) * Nat.cast 2 then packBit i_1 (x.2.1 - 1 - 1 - i_1) (s ⟨i_1, h⟩).1.val (s ⟨i_1, h⟩).2.val (x.2.2 (i_1 + 1))
          (x.2.2 i_1) else 0))) q51 q156 :) :); have q159 := (Transfer.tr_ex (Arr State q42) _ (fun N => ∀ (x : NSA.Obj.El State) (s : NSA.Obj.El q38), ieval (ieval N x) s = next k x s) (fun (i : ShelfModel.Sample) => fun
          (N : ℕ × ℕ × Stack → (Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) → ℕ × ℕ × Stack) =>
          ∀ (x : ℕ × ℕ × Stack), ∀ (s : Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2) → Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2 * (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)) × Fin (Nat.cast 100 * (q2 i + 1) * Nat.cast 2)), @Eq
          (ℕ × ℕ × Stack) (N x s) (@ite (ℕ × ℕ × Stack) (x.2.1 = Nat.cast 100 * (q2 i + 1)) (Classical.propDecidable (x.2.1 = Nat.cast 100 * (q2 i + 1))) (x.1 - 1, Nat.cast 100 * (q2 i + 1) * Nat.cast 2, fun i => unfoldBit (x.2.2 (i / 2)))
          (x.1, x.2.1 - 1, fun i_1 => if h : i_1 < Nat.cast 100 * (q2 i + 1) * Nat.cast 2 then packBit i_1 (x.2.1 - 1 - 1 - i_1) (s ⟨i_1, h⟩).1.val (s ⟨i_1, h⟩).2.val (x.2.2 (i_1 + 1)) (x.2.2 i_1) else 0))) q44 q158 :);
          have q161 := (Transfer.finish _ _ q159 (fun (q160 : ShelfModel.Sample) => @q0 (q2 q160)) :); (Transfer.doneBase q1 _ q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q162 :)
        exact Transfer.doneClose _ _ q164); clear k vanish rule h; intro k); exact ⟨fun _ _ => _, fun x s => rfl⟩
  have := h.cost
  have := coins_nonempty k
  have := Scale.small_hFin (succMod (size h).2.2.2.2)
  have hx : Good k (node k (base k) (monoStack A)) :=
    good_mk.mpr ⟨le_rfl,le_rfl,by (suffices q0 : ∀ {k : ℕ}, Nat.cast 100 * (k + 1) ≤ Nat.cast 100 * (k + 1) * Nat.cast 2 from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q20 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                        (Nat.cast 100)) :); have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (@instAddHy._proof_1 ℕ instAddNat k 1) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1) q5 q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q2 i + 1))
                                        (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (base k) 2) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q11
                                        (@Transfer.tr_std q1 ℕ _)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (width k) _ (fun i => Nat.cast 100 * (q2 i + 1) * Nat.cast 2) q11 q13 :);
                                        have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => @q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                      exact Transfer.doneClose _ _ q20); rename_i qc1 qc0; clear k vanish rule h N hN qc1 qc0 this; intro k); push_cast; omega⟩
  have npos := descend (steps k) N (countdown k) (Good k) (R.merit h)
    (fun x hx pos => by
      obtain ⟨s,hs⟩ := advance rule h x hx pos
      exact ⟨s,by rw [hN]; exact hs⟩)
    _ hx (by rw [countdown_mk]; exact le_rfl) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ ×ᵢ fixed Stack)) J) ‹Plot x›))) (legal_auto (width k) J)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed Stack)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ ×ᵢ fixed Stack)) J) ‹Plot x›)))))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ ×ᵢ fixed Stack)) J) ‹Plot x›))) (legal_auto k J)))) (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base k)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed Stack)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ ×ᵢ fixed Stack)) J) ‹Plot x›))))))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed Stack)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) (fixed ℕ ×ᵢ fixed Stack)) J) ‹Plot x›))))) (legal_auto (width k) J))))) (legal_merit _ _)
  have p := den_pos h hx
  simp only [node,ifst_ipair,isnd_ipair] at p
  rw [merit_mk, div_le_iff₀ p,zero_mul] at npos
  have rk := (total_init A _ (by (suffices q0 : ∀ {k : ℕ}, Nat.cast 3 ≤ Nat.cast 100 * (k + 1) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                     have q19 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                       (Nat.cast 3)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 100)) :);
                                       have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                       have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℕ 1) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat k 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1) q7 q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instMulHy._proof_1 ℕ instMulNat 100 (k + 1)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (base k) _ (fun i => Nat.cast 100 * (q2 i + 1)) q5 q12 :);
                                       have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => @q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                     exact Transfer.doneClose _ _ q19); rename_i qc1 qc0; clear k vanish rule h N hN qc1 qc0 this hx npos p; intro k); push_cast; omega)).trans npos
  unfold Hom.rank at rk
  have eqn := Sub.dim_eq_zero.mp (le_antisymm rk (Sub.dim_nonneg _))
  ext x
  have hx : R.read k A x ∈ₕ (R.read k A).range := Hom.mem_range.mpr ⟨x,rfl⟩
  simpa [eqn] using hx

end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
