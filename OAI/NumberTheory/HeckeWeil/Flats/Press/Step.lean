-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Layer
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Compressed
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tune

/-! Executing a strategy move with slack. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Tune

variable {c : Scale} {f : Format c}
variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

/-- Potential slack for additive errors. -/
def slack (c : Scale) (x : ℕ) := x / c.r ^ 6

/-- Cut budget per counter. -/
def budget (c : Scale) (x : ℕ) := x / c.r ^ 9

set_option maxHeartbeats 4000000 in
/-- With room in all parameters and enough remaining high bits, advance one layer, going
from potential limit `x` to `y`. `r` here is the geometric contraction ratio; we must
allow `y` to cover `r*x` plus slack. -/
theorem step (v : Sound rates a b r m)
    (eqd : f.D = D) (nn : 0 ≤ r)
    (τ : ℕ) (ample : ⌜1000000⌝ ≤ τ) (small : τ ≤ c.M)
    (sq : size v ≤ τ) (pack : 2 ^ k ≤ τ)
    (fits : Fits D D' rates c.r c.p m)
    (room : τ ^ ⌜100⌝ * f.progress ≤ c.p) (hi : k ≤ f.n)
    (s : Stock f) (n : ℕ) (time : n + 3 ≤ c.p)
    (x y : ℕ) (lo : target c ≤ x) (bound : x ≤ c.E * c.p)
    (left : r * x + slack c x ≤ (y : ℝ)) :
    ∃ (f' : Format c) (s' : Stock f'),
      f'.D = D' ∧ f'.progress = τ ^ ⌜100⌝ * f.progress ∧ f'.n = f.n - k ∧
      Advance (s.stage a x) (s'.stage b y) n 3 := by
  subst D
  simp only [size, max_le_iff] at sq
  obtain ⟨⟨⟨hS, hA⟩, hR, hL⟩, ⟨hC, hT⟩, hN, hcost, hD, hH, hlen⟩ := sq
  let t : Turn f :=
    ⟨τ, ample, small, room, m.shape, hS, hA, hR, hL, hC, hT, D', hD.trans small, k, pack,
      f.n - k, (Nat.sub_add_cancel hi).symm, m.stencil, hH,
      fun i => (le_peak (fun j => (m.stencil.path j).length) i).trans hlen⟩
  obtain ⟨tax, htax, o⟩ := fits
  obtain ⟨sell, hon⟩ := seller o f.J (Turn.cap c)
  -- Additive costs fit the slack.
  have cash : v.bound.choose * (2 * budget c x) +
      v.bound.choose * (tax + 1) * Fintype.card (f.B × t.Z) ≤ slack c x := by
    have : v.bound.choose ≤ τ := hcost
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instNeZeroSucc 1
     have q3 := Sound.bound v
     let q4 := Exists.choose q3
     let q5 := q4 * (2 * budget c x)
     let q6 := Fintype.card (f.B × (Vec t.h × Vec (Press.lo c)) × Vec t.k)
     let q7 := q4 * (tax + 1) * q6
     let q8 := q5 + q7
     let q10 := Oom.V c.M
     let q11 := Oom.dot (Int.ofNat 1) q10 Oom.dotZ
     let q12 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU q11
     have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995994000000000000000000000000000000000000)
       (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993999999999999999999999999999999999999999999999999999999)
     have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q10 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q18 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993999999999999999999999999999999999999999999999999999998)
     have q19 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q18
     have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2999999999999999999999999999999999999) (Int.ofNat 2999999999999999999999999999999999998999999999999999997)
     have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.negSucc 2999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q23 := @Eq.refl ℤ (Int.negSucc 2999999999999999999999999999999999998999999999999999996)
     have q24 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q23
     have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999998)
       (Int.ofNat 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997999999999999999999)
     have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q10 (Int.negSucc 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q28 := @Eq.refl ℤ (Int.negSucc 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997999999999999999998)
     have q29 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q28
     have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999999)
       (Int.ofNat 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999998999999999999999999)
     have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q10 (Int.negSucc 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q33 := @Eq.refl ℤ (Int.negSucc 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999998999999999999999998)
     have q34 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q33
     have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999998)
       (Int.ofNat 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999998000000000000001897)
     have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q10 (Int.negSucc 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q38 := @Eq.refl ℤ (Int.negSucc 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999998000000000000001896)
     have q39 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.negSucc 1896) (Int.negSucc 999999999999999999) (Int.negSucc 0) q38
     have q43 := fun (q9 : Oom.Miss false q12 → False) (q13 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993999999999999999999999999999999999999) q10 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
       (Int.negSucc 2999999999999999999999999999999999998) q10 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) q10 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999998) q10 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1896) Oom.dotU (Oom.dot
       (Int.negSucc 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) q10 Oom.dotZ)) → False) => have q41 := (fun (q15 : Oom.Holds false q12) => have q20 := (Oom.fuse_pos _ _ _ _ _ _ q19
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); have q25 := (Oom.fuse_pos _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
       (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :);
       have q35 := (Oom.fuse_pos _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); have q40 := (Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); (q13 q20 q25 q30 q35 q40 :) :); (Oom.pivot _ _ (fun (q14 : Oom.Miss false q12) => q9 q14) q41 :)
     have q46 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q10 _ _ rfl) q44)
     have q47 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     have q48 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
     have q51 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
     have q52 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q51)
     have q53 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q52
     have q57 := Oom.fuse_neg _ _ _ _ _ _ q50 rfl rfl rfl false false q56
     let q59 := Oom.V c.R
     let q60 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q10 Oom.dotZ))
     let q62 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 2) q59 q11)
     let q63 := Oom.dot (Int.ofNat 2) q10 Oom.dotZ
     have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995994) (Int.ofNat 1)
     have q72 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993999999999999999999999999999999999999)
     have q73 := Oom.fuse_right _ _ _ _ _ _ q71 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993999999999999999999999999999999999999) q72
     have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q59 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q77 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
     have q78 := Oom.fuse_both _ _ _ _ _ _ q77 q10 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 2999999999999999999999999999999999998) rfl
     have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q59 (Int.negSucc 2) (Int.ofNat 1) rfl
     have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
     have q82 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999599999999999999999999999999999999995994) (Int.ofNat 1)
     have q83 := @Eq.refl ℤ (Int.negSucc 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997)
     have q84 := Oom.fuse_both _ _ _ _ _ _ q82 q10 (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) q83
     have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q59 (Int.negSucc 1999999999999999999599999999999999999999999999999999995993) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999499999999999999799999999999999999999999999999999997997) (Int.ofNat 1)
     have q89 := @Eq.refl ℤ (Int.negSucc 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999998)
     have q90 := Oom.fuse_both _ _ _ _ _ _ q88 q10 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999998) q89
     have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q59 (Int.negSucc 999499999999999999799999999999999999999999999999999997996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q94 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1997999999999999999599999999999999999999999999999999995994) (Int.ofNat 1)
     have q95 := @Eq.refl ℤ (Int.negSucc 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997)
     have q96 := Oom.fuse_both _ _ _ _ _ _ q94 q10 (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) q95
     have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q59 (Int.negSucc 1997999999999999999599999999999999999999999999999999995993) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.negSucc 1896) (Int.ofNat 0) (Int.negSucc 1896) (@Eq.refl ℤ (Int.negSucc 1896))
     have q102 := fun (q58 : Oom.Miss false q60 → False) (q61 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993) q59 Oom.dotZ)) → Oom.Miss true q62 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1999999999999999999599999999999999999999999999999999995993) q59 q63)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 999499999999999999799999999999999999999999999999999997996) q59 q11)) → Oom.Miss true (Oom.dot (Int.negSucc 1896) Oom.dotU (Oom.dot
       (Int.negSucc 1997999999999999999599999999999999999999999999999999995993) q59 q63)) → False) (q64 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993999999999999999999999999999999999999) q10 Oom.dotZ))) (q65 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
       (Oom.dot (Int.negSucc 2999999999999999999999999999999999998) q10 Oom.dotZ))) (q66 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1999999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) q10 Oom.dotZ))) (q67 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 999499999999999999799999999999999999999999999999999997996999999999999999999999999999999999998) q10 Oom.dotZ))) (q68 : Oom.Miss true (Oom.dot (Int.negSucc 1896) Oom.dotU (Oom.dot
       (Int.negSucc 1997999999999999999599999999999999999999999999999999995993999999999999999999999999999999999997) q10 Oom.dotZ))) => have q100 := (fun (q70 : Oom.Holds false q60) =>
       have q76 := (Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl true _ q64 q70 :); have q81 := (Oom.fuse_pos _ _ _ _ _ _ q80 rfl rfl rfl true _ q65 q70 :); have q87 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ q66 q70 :);
       have q93 := (Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ q67 q70 :); have q99 := (Oom.fuse_pos _ _ _ _ _ _ q98 rfl rfl rfl true _ q68 q70 :); (q61 q76 q81 q87 q93 q99 :) :);
       (Oom.pivot _ _ (fun (q69 : Oom.Miss false q60) => q58 q69) q100 :)
     let q104 := Oom.V (shield 1000000000000000000 * c.R0)
     have q106 := fun (q103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 0) q104 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q104 q59 _ _ rfl) q103)
     have q107 := Oom.fuse_right _ _ _ _ _ _ q47 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q108 := Oom.fuse_left _ _ _ _ _ _ q107 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q59 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q111 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
     have q112 := Oom.fuse_right _ _ _ _ _ _ q111 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q113 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q104 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q118 := fun (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q116)
     have q119 := Oom.fuse_right _ _ _ _ _ _ q47 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q120 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q123 := Oom.fuse_cancel _ _ _ _ _ _ q53 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q126 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q10 Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q127 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q126
     have q128 := Oom.fuse_neg _ _ _ _ _ _ q122 rfl rfl rfl false false q127
     have q129 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q118 q128)
     have q130 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q129
     have q133 := Oom.fuse_neg _ _ _ _ _ _ q115 rfl rfl rfl false false q132
     have q134 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q104 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q133
     have q135 := Oom.fuse_cancel _ _ _ _ _ _ q53 q10 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q138 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q134)
     have q139 := Oom.fuse_neg _ _ _ _ _ _ q110 rfl rfl rfl false false q138
     let q141 := Oom.V c.S
     let q142 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q141 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q59 Oom.dotZ))
     let q144 := Oom.dot (Int.ofNat 4006) q59 Oom.dotZ
     let q145 := Oom.dot (Int.ofNat 4006) q59 q63
     have q153 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
     have q154 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993)
     have q155 := Oom.fuse_both _ _ _ _ _ _ q153 q59 (Int.ofNat 4006) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993) q154
     have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q141 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q159 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999600) (Int.ofNat 1)
     have q160 := Oom.fuse_left _ _ _ _ _ _ q159 q10 (Int.ofNat 2) (Int.ofNat 2) rfl
     have q161 := Oom.fuse_both _ _ _ _ _ _ q160 q59 (Int.ofNat 4006) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1999999999999999999599999999999999999999999999999999995993) rfl
     have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q141 (Int.negSucc 1999999999999999999599) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999499999999999999800) (Int.ofNat 1)
     have q166 := Oom.fuse_left _ _ _ _ _ _ q165 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q167 := Oom.fuse_both _ _ _ _ _ _ q166 q59 (Int.ofNat 2003) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999499999999999999799999999999999999999999999999999997996) rfl
     have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q141 (Int.negSucc 999499999999999999799) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q171 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1997999999999999999600) (Int.ofNat 1)
     have q172 := Oom.fuse_left _ _ _ _ _ _ q171 q10 (Int.ofNat 2) (Int.ofNat 2) rfl
     have q173 := Oom.fuse_both _ _ _ _ _ _ q172 q59 (Int.ofNat 4006) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1997999999999999999599999999999999999999999999999999995993) rfl
     have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q141 (Int.negSucc 1997999999999999999599) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.negSucc 1896) (Int.ofNat 0) (Int.negSucc 1896) rfl
     have q179 := fun (q140 : Oom.Miss false q142 → False) (q143 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q141 q144)) → Oom.Miss true q62 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1999999999999999999599) q141 q145)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999499999999999999799) q141 (Oom.dot (Int.ofNat 2003) q59 q11))) → Oom.Miss true (Oom.dot
       (Int.negSucc 1896) Oom.dotU (Oom.dot (Int.negSucc 1997999999999999999599) q141 q145)) → False) (q146 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995993) q59 Oom.dotZ))) (q147 : Oom.Miss true q62) (q148 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1999999999999999999599999999999999999999999999999999995993) q59 q63))) (q149 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999499999999999999799999999999999999999999999999999997996) q59 q11)))
       (q150 : Oom.Miss true (Oom.dot (Int.negSucc 1896) Oom.dotU (Oom.dot (Int.negSucc 1997999999999999999599999999999999999999999999999999995993) q59 q63))) => have q177 := (fun (q152 : Oom.Holds false q142) =>
       have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 rfl rfl rfl true _ q146 q152 :); have q164 := (Oom.fuse_pos _ _ _ _ _ _ q163 rfl rfl rfl true _ q148 q152 :); have q170 := (Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ q149 q152 :);
       have q176 := (Oom.fuse_pos _ _ _ _ _ _ q175 rfl rfl rfl true _ q150 q152 :); (q143 q158 q147 q164 q170 q176 :) :); (Oom.pivot _ _ (fun (q151 : Oom.Miss false q142) => q140 q151) q177 :)
     let q181 := Oom.V (shield 1000000000000000000 * c.dS)
     have q183 := fun (q180 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q141 (Oom.dot (Int.negSucc 0) q181 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q181 q141 _ _ rfl) q180)
     have q184 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q185 := Oom.fuse_left _ _ _ _ _ _ q184 q181 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q141 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q188 := Oom.fuse_right _ _ _ _ _ _ q111 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q189 := Oom.fuse_left _ _ _ _ _ _ q188 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q181 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q194 := fun (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q192)
     have q195 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q196 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q199 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q202 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q59 Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q203 := Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q202
     have q204 := Oom.fuse_neg _ _ _ _ _ _ q198 rfl rfl rfl false false q203
     have q205 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q194 q204)
     have q206 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q208 := Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q205
     have q209 := Oom.fuse_neg _ _ _ _ _ _ q191 rfl rfl rfl false false q208
     have q210 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q181 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q209
     have q211 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q181 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q214 := Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q210)
     have q215 := Oom.fuse_neg _ _ _ _ _ _ q187 rfl rfl rfl false false q214
     let q217 := Oom.V c.dp
     let q218 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 999999999999999999) q141 Oom.dotZ))
     let q220 := Oom.dot (Int.ofNat 4) q141 q144
     let q221 := Oom.dot (Int.ofNat 400) q141 q145
     let q222 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1999) q217 q221)
     let q223 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1998) q217 q221)
     let q224 := Oom.dot (Int.negSucc 1896) Oom.dotU (Oom.dot (Int.negSucc 1997) q217 q221)
     have q232 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
     have q233 := Oom.fuse_left _ _ _ _ _ _ q232 q59 (Int.ofNat 4006) (Int.ofNat 4006) (@Eq.refl ℤ (Int.ofNat 4006))
     have q234 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
     have q235 := Oom.fuse_both _ _ _ _ _ _ q233 q141 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q234
     have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q217 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q239 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000) (Int.ofNat 1)
     have q240 := Oom.fuse_left _ _ _ _ _ _ q239 q10 (Int.ofNat 2) (Int.ofNat 2) rfl
     have q241 := Oom.fuse_left _ _ _ _ _ _ q240 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q242 := Oom.fuse_both _ _ _ _ _ _ q241 q141 (Int.ofNat 400) (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999599) rfl
     have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q217 (Int.negSucc 1999) (Int.ofNat 1) rfl
     have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q246 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999) (Int.ofNat 2)
     have q247 := Oom.fuse_left _ _ _ _ _ _ q246 q10 (Int.ofNat 2) (Int.ofNat 1) rfl
     have q248 := Oom.fuse_left _ _ _ _ _ _ q247 q59 (Int.ofNat 4006) (Int.ofNat 2003) rfl
     have q249 := Oom.fuse_both _ _ _ _ _ _ q248 q141 (Int.ofNat 400) (Int.negSucc 999999999999999999) (Int.negSucc 999499999999999999799) rfl
     have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q217 (Int.negSucc 1998) (Int.ofNat 1) rfl
     have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q253 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1998) (Int.ofNat 1)
     have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q10 (Int.ofNat 2) (Int.ofNat 2) rfl
     have q255 := Oom.fuse_left _ _ _ _ _ _ q254 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q256 := Oom.fuse_both _ _ _ _ _ _ q255 q141 (Int.ofNat 400) (Int.negSucc 999999999999999999) (Int.negSucc 1997999999999999999599) rfl
     have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q217 (Int.negSucc 1997) (Int.ofNat 1) rfl
     have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.negSucc 1896) (Int.ofNat 0) (Int.negSucc 1896) rfl
     have q262 := fun (q216 : Oom.Miss false q218 → False) (q219 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q217 q220)) → Oom.Miss true q62 → Oom.Miss true q222 → Oom.Miss true q223 → Oom.Miss true q224 → False) (q225 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
       (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q141 q144))) (q226 : Oom.Miss true q62) (q227 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1999999999999999999599) q141 q145))) (q228 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999499999999999999799) q141 (Oom.dot (Int.ofNat 2003) q59 q11)))) (q229 : Oom.Miss true (Oom.dot
       (Int.negSucc 1896) Oom.dotU (Oom.dot (Int.negSucc 1997999999999999999599) q141 q145))) => have q260 := (fun (q231 : Oom.Holds false q218) => have q238 := (Oom.fuse_pos _ _ _ _ _ _ q237 rfl rfl rfl true _ q225 q231 :);
       have q245 := (Oom.fuse_pos _ _ _ _ _ _ q244 rfl rfl rfl true _ q227 q231 :); have q252 := (Oom.fuse_pos _ _ _ _ _ _ q251 rfl rfl rfl true _ q228 q231 :); have q259 := (Oom.fuse_pos _ _ _ _ _ _ q258 rfl rfl rfl true _ q229 q231 :);
       (q219 q238 q226 q245 q252 q259 :) :); (Oom.pivot _ _ (fun (q230 : Oom.Miss false q218) => q216 q230) q260 :)
     have q265 := fun (q263 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q217 _ _ rfl) q263)
     have q266 := Oom.fuse_right _ _ _ _ _ _ q47 q141 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q267 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q217 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q270 := Oom.fuse_cancel _ _ _ _ _ _ q53 q141 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q273 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q141 Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q274 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q273
     have q275 := Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl false false q274
     let q277 := Oom.V c.dJ
     let q278 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q277 (Oom.dot (Int.negSucc 999999999999999999) q217 Oom.dotZ))
     let q280 := Oom.dot (Int.negSucc 9999) q217 q220
     have q288 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
     have q289 := Oom.fuse_left _ _ _ _ _ _ q288 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q290 := Oom.fuse_left _ _ _ _ _ _ q289 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q291 := Oom.fuse_both _ _ _ _ _ _ q290 q217 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
     have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q277 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) rfl
     have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q297 := fun (q276 : Oom.Miss false q278 → False) (q279 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000000999999999999999999) q277 q280)) → Oom.Miss true q62 → Oom.Miss true q222 → Oom.Miss true q223 → Oom.Miss true q224 → False) (q281 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q217 q220))) (q282 : Oom.Miss true q62) (q283 : Oom.Miss true q222) (q284 : Oom.Miss true q223) (q285 : Oom.Miss true q224) => have q295 := (fun
       (q287 : Oom.Holds false q278) => have q294 := (Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl true _ q281 q287 :); (q279 q294 q282 q283 q284 q285 :) :); (Oom.pivot _ _ (fun (q286 : Oom.Miss false q278) => q276 q286) q295 :)
     have q300 := fun (q298 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q277 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q277 _ _ rfl) q298)
     have q301 := Oom.fuse_right _ _ _ _ _ _ q47 q217 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q302 := Oom.fuse_left _ _ _ _ _ _ q301 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q277 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q305 := Oom.fuse_cancel _ _ _ _ _ _ q53 q217 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q308 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q217 Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q309 := Oom.fuse_pos _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q308
     have q310 := Oom.fuse_neg _ _ _ _ _ _ q304 rfl rfl rfl false false q309
     let q312 := Oom.V c.dT
     let q313 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q312 (Oom.dot (Int.negSucc 999999999999999999) q277 Oom.dotZ))
     have q322 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
     have q323 := Oom.fuse_left _ _ _ _ _ _ q322 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q324 := Oom.fuse_left _ _ _ _ _ _ q323 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q325 := Oom.fuse_left _ _ _ _ _ _ q324 q217 (Int.negSucc 9999) (Int.negSucc 9999) rfl
     have q326 := Oom.fuse_right _ _ _ _ _ _ q325 q277 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
     have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q312 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
     have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q332 := fun (q311 : Oom.Miss false q313 → False) (q314 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000000) q312 q280)) → Oom.Miss true q62 → Oom.Miss true q222 → Oom.Miss true q223 → Oom.Miss true q224 → False) (q315 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000000999999999999999999) q277 q280))) (q316 : Oom.Miss true q62) (q317 : Oom.Miss true q222) (q318 : Oom.Miss true q223) (q319 : Oom.Miss true q224) => have q330 := (fun (q321 : Oom.Holds false q313) =>
       have q329 := (Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl true _ q315 q321 :); (q314 q329 q316 q317 q318 q319 :) :); (Oom.pivot _ _ (fun (q320 : Oom.Miss false q313) => q311 q320) q330 :)
     have q335 := fun (q333 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q312 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q312 _ _ rfl) q333)
     have q336 := Oom.fuse_right _ _ _ _ _ _ q47 q277 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q337 := Oom.fuse_left _ _ _ _ _ _ q336 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q312 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q340 := Oom.fuse_cancel _ _ _ _ _ _ q53 q277 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q343 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot (Int.negSucc 999999999999999999) q277 Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q344 := Oom.fuse_pos _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q343
     have q345 := Oom.fuse_neg _ _ _ _ _ _ q339 rfl rfl rfl false false q344
     let q347 := Oom.V c.h
     let q348 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.negSucc 999999999999999999) q312 Oom.dotZ))
     let q350 := Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.negSucc 0) q312 q280)
     let q351 := Oom.dot (Int.ofNat 1) Oom.dotU q350
     have q359 := Oom.fuse_left _ _ _ _ _ _ q53 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q360 := Oom.fuse_left _ _ _ _ _ _ q359 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q361 := Oom.fuse_left _ _ _ _ _ _ q360 q217 (Int.negSucc 9999) (Int.negSucc 9999) rfl
     have q362 := Oom.fuse_both _ _ _ _ _ _ q361 q312 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
     have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q368 := fun (q346 : Oom.Miss false q348 → False) (q349 : Oom.Miss true q351 → Oom.Miss true q62 → Oom.Miss true q222 → Oom.Miss true q223 → Oom.Miss true q224 → False) (q352 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 1000000000000000000) q312 q280))) (q353 : Oom.Miss true q62) (q354 : Oom.Miss true q222) (q355 : Oom.Miss true q223) (q356 : Oom.Miss true q224) => have q366 := (fun (q358 : Oom.Holds false q348) =>
       have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl true _ q352 q358 :); (q349 q365 q353 q354 q355 q356 :) :); (Oom.pivot _ _ (fun (q357 : Oom.Miss false q348) => q346 q357) q366 :)
     have q371 := fun (q369 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q347 _ _ rfl) q369)
     have q372 := Oom.fuse_right _ _ _ _ _ _ q47 q312 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q373 := Oom.fuse_left _ _ _ _ _ _ q372 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q376 := Oom.fuse_cancel _ _ _ _ _ _ q53 q312 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q379 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q312 Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q380 := Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q379
     have q381 := Oom.fuse_neg _ _ _ _ _ _ q375 rfl rfl rfl false false q380
     let q383 := Oom.L q4
     let q384 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q383 q11)
     let q386 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 2) q59 Oom.dotZ))
     let q387 := Oom.dot (Int.ofNat 400) q141 (Oom.dot (Int.ofNat 4006) q59 q11)
     let q388 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 1999) q217 q387))
     let q389 := Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 1998) q217 q387)
     let q390 := Oom.dot (Int.ofNat 2) Oom.dotU q389
     let q391 := Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 1997) q217 q387)
     let q392 := Oom.dot (Int.negSucc 1896) Oom.dotU q391
     have q400 := Oom.fuse_right _ _ _ _ _ _ q53 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q401 := Oom.fuse_left _ _ _ _ _ _ q400 q59 (Int.negSucc 2) (Int.negSucc 2) rfl
     have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q383 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
     have q405 := Oom.fuse_both _ _ _ _ _ _ q53 q10 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
     have q406 := Oom.fuse_left _ _ _ _ _ _ q405 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q407 := Oom.fuse_left _ _ _ _ _ _ q406 q141 (Int.ofNat 400) (Int.ofNat 400) rfl
     have q408 := Oom.fuse_left _ _ _ _ _ _ q407 q217 (Int.negSucc 1999) (Int.negSucc 1999) (@Eq.refl ℤ (Int.negSucc 1999))
     have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q383 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q412 := Oom.fuse_left _ _ _ _ _ _ q407 q217 (Int.negSucc 1998) (Int.negSucc 1998) rfl
     have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q383 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
     have q416 := Oom.fuse_left _ _ _ _ _ _ q407 q217 (Int.negSucc 1997) (Int.negSucc 1997) rfl
     have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q383 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.negSucc 1896) (Int.ofNat 0) (Int.negSucc 1896) (@Eq.refl ℤ (Int.negSucc 1896))
     have q422 := fun (q382 : Oom.Miss false q384 → False) (q385 : Oom.Miss true q351 → Oom.Miss true q386 → Oom.Miss true q388 → Oom.Miss true q390 → Oom.Miss true q392 → False) (q393 : Oom.Miss true q351) (q394 : Oom.Miss true q62)
       (q395 : Oom.Miss true q222) (q396 : Oom.Miss true q223) (q397 : Oom.Miss true q224) => have q420 := (fun (q399 : Oom.Holds false q384) => have q404 := (Oom.fuse_pos _ _ _ _ _ _ q403 rfl rfl rfl true _ q394 q399 :);
       have q411 := (Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q395 q399 :); have q415 := (Oom.fuse_pos _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q396 q399 :);
       have q419 := (Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q397 q399 :); (q385 q393 q404 q411 q415 q419 :) :);
       (Oom.pivot _ _ (fun (q398 : Oom.Miss false q384) => q382 q398) q420 :)
     let q424 := Oom.dot (Int.negSucc 0) q383 Oom.dotZ
     let q425 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L τ) q424)
     have q430 := Oom.fuse_left _ _ _ _ _ _ q53 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q431 := Oom.fuse_right _ _ _ _ _ _ q430 q383 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 (Oom.L τ) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q437 := fun (q423 : Oom.Miss false q425 → False) (q426 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L τ) q11)) → False) (q427 : Oom.Miss false q384) => have q435 := (fun
       (q429 : Oom.Holds false q425) => have q434 := (Oom.fuse_pos _ _ _ _ _ _ q433 rfl rfl rfl false _ q427 q429 :); (q426 q434 :) :); (Oom.pivot _ _ (fun (q428 : Oom.Miss false q425) => q423 q428) q435 :)
     have q440 := fun (q438 : Oom.Miss false q425) => Oom.Laws.L_leRow _ _ this (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q383 _ _ q424 rfl) q438)
     let q442 := Oom.L c.M
     let q443 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.negSucc 0) (Oom.L τ) Oom.dotZ))
     let q445 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q442 q11)
     have q449 := Oom.fuse_right _ _ _ _ _ _ q430 (Oom.L τ) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q455 := fun (q441 : Oom.Miss false q443 → False) (q444 : Oom.Miss false q445 → False) (q446 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L τ) q11))) => have q453 := (fun
       (q448 : Oom.Holds false q443) => have q452 := (Oom.fuse_pos _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q446 q448 :); (q444 q452 :) :);
       (Oom.pivot _ _ (fun (q447 : Oom.Miss false q443) => q441 q447) q453 :)
     have q458 := fun (q456 : Oom.Miss false q443) => Oom.Laws.L_leRow _ _ small (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q442 _ _ rfl) q456)
     have q459 := Oom.fuse_right _ _ _ _ _ _ q47 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q460 := Oom.fuse_left _ _ _ _ _ _ q459 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 q442 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q463 := Oom.fuse_cancel _ _ _ _ _ _ q53 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q466 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
     have q467 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) q11) :) q466
     have q468 := Oom.fuse_pos _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q467
     have q469 := Oom.fuse_neg _ _ _ _ _ _ q462 rfl rfl rfl false false q468
     have q470 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q442 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q469
     have q471 := Oom.combine _ _ _ q437 q440 (Oom.combine _ _ _ q455 q458 q470)
     let q473 := Oom.dot (Int.ofNat 1) q383 Oom.dotZ
     let q474 := Oom.dot (Int.ofNat 0) Oom.dotU q473
     let q476 := Oom.dot (Int.negSucc 0) Oom.dotU q424
     have q486 := Oom.fuse_cancel _ _ _ _ _ _ q53 q383 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q490 := fun (q472 : Oom.Miss false q474 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q350) → False)
       (q475 : Oom.Miss true q386 → Oom.Miss true q351 → Oom.Miss true q476 → Oom.Miss true q388 → Oom.Miss true q390 → Oom.Miss true q392 → False) (q477 : Oom.Miss true q351) (q478 : Oom.Miss true q386) (q479 : Oom.Miss true q388)
       (q480 : Oom.Miss true q390) (q481 : Oom.Miss true q392) => have q483 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 1) q350 rfl q477 :); have q484 := (fun (q482 : Oom.Miss false q474) => q472 q482 q483 :); have q489 := (fun
       (q485 : Oom.Holds false q474) => have q488 := (Oom.fuse_pos _ _ _ _ _ _ q487 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q485 :); (q475 q478 q477 q488 q479 q480 q481 :) :); (Oom.pivot _ _ q484 q489 :)
     let q492 := Oom.L (2 ^ c.dp)
     let q493 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q492 (Oom.dot (Int.negSucc 0) q217 Oom.dotZ))
     let q495 := Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.negSucc 0) q312 q220)
     let q496 := Oom.dot (Int.negSucc 9999) q492 q495
     have q501 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
     have q502 := Oom.fuse_left _ _ _ _ _ _ q501 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q503 := Oom.fuse_left _ _ _ _ _ _ q502 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q504 := Oom.fuse_right _ _ _ _ _ _ q503 q217 (Int.negSucc 0) (Int.negSucc 9999) rfl
     have q505 := Oom.fuse_left _ _ _ _ _ _ q504 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q506 := Oom.fuse_left _ _ _ _ _ _ q505 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q492 (Int.negSucc 9999) (Int.ofNat 1) rfl
     have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q512 := fun (q491 : Oom.Miss false q493 → False) (q494 : Oom.Miss false q474 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q496) → False) (q497 : Oom.Miss false q474) (q498 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU q350)) => have q510 := (fun (q500 : Oom.Holds false q493) => have q509 := (Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl true _ q498 q500 :); (q494 q497 q509 :) :);
       (Oom.pivot _ _ (fun (q499 : Oom.Miss false q493) => q491 q499) q510 :)
     have q513 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
     let q515 := Oom.L c.p
     let q516 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q515 (Oom.dot (Int.negSucc 0) q492 Oom.dotZ))
     let q518 := Oom.dot (Int.negSucc 9999) q515 q495
     have q523 := Oom.fuse_left _ _ _ _ _ _ q503 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q524 := Oom.fuse_left _ _ _ _ _ _ q523 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q525 := Oom.fuse_right _ _ _ _ _ _ q524 q492 (Int.negSucc 0) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
     have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q515 (Int.negSucc 9999) (Int.ofNat 1) rfl
     have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q531 := fun (q514 : Oom.Miss false q516 → False) (q517 : Oom.Miss false q474 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q518) → False) (q519 : Oom.Miss false q474) (q520 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU q496)) => have q529 := (fun (q522 : Oom.Holds false q516) => have q528 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ q520 q522 :); (q517 q519 q528 :) :);
       (Oom.pivot _ _ (fun (q521 : Oom.Miss false q516) => q514 q521) q529 :)
     have q534 := fun (q532 : Oom.Miss false q516) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q492 q515 _ _ rfl) q532)
     let q536 := Oom.L (c.p ^ shield 10000)
     let q537 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q536 (Oom.dot (Int.negSucc 9999) q515 Oom.dotZ))
     let q539 := Oom.dot (Int.negSucc 0) q536 q495
     have q544 := Oom.fuse_left _ _ _ _ _ _ q360 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q545 := Oom.fuse_left _ _ _ _ _ _ q544 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q546 := Oom.fuse_right _ _ _ _ _ _ q545 q515 (Int.negSucc 9999) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
     have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 q536 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q552 := fun (q535 : Oom.Miss false q537 → False) (q538 : Oom.Miss false q474 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q539) → False) (q540 : Oom.Miss false q474) (q541 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU q518)) => have q550 := (fun (q543 : Oom.Holds false q537) => have q549 := (Oom.fuse_pos _ _ _ _ _ _ q548 rfl rfl rfl true _ q541 q543 :); (q538 q540 q549 :) :);
       (Oom.pivot _ _ (fun (q542 : Oom.Miss false q537) => q535 q542) q550 :)
     have q553 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
     let q555 := Oom.L c.h
     let q556 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.negSucc 0) q536 Oom.dotZ))
     let q558 := Oom.dot (Int.negSucc 0) q555 q495
     have q563 := Oom.fuse_right _ _ _ _ _ _ q545 q536 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q569 := fun (q554 : Oom.Miss false q556 → False) (q557 : Oom.Miss false q474 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q558) → False) (q559 : Oom.Miss false q474) (q560 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU q539)) => have q567 := (fun (q562 : Oom.Holds false q556) => have q566 := (Oom.fuse_pos _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q560 q562 :);
       (q557 q559 q566 :) :); (Oom.pivot _ _ (fun (q561 : Oom.Miss false q556) => q554 q561) q567 :)
     have q572 := fun (q570 : Oom.Miss false q556) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q536 q555 _ _ rfl) q570)
     let q574 := Oom.dot (Int.negSucc 0) q555 (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.negSucc 0) q312 (Oom.dot (Int.ofNat 4) q141 (Oom.dot (Int.ofNat 4000) q59 Oom.dotZ))))
     let q575 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) q574)
     let q577 := Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 6) q59 Oom.dotZ)
     have q582 := Oom.fuse_both _ _ _ _ _ _ q53 q59 (Int.ofNat 6) (Int.ofNat 4000) (Int.ofNat 4006) rfl
     have q583 := Oom.fuse_right _ _ _ _ _ _ q582 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q584 := Oom.fuse_right _ _ _ _ _ _ q583 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q585 := Oom.fuse_right _ _ _ _ _ _ q584 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q586 := Oom.fuse_right _ _ _ _ _ _ q585 q555 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q592 := fun (q573 : Oom.Miss false q575 → False) (q576 : Oom.Miss false q474 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q577) → False) (q578 : Oom.Miss false q474) (q579 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU q558)) => have q590 := (fun (q581 : Oom.Holds false q575) => have q589 := (Oom.fuse_pos _ _ _ _ _ _ q588 rfl rfl rfl true _ q579 q581 :); (q576 q578 q589 :) :);
       (Oom.pivot _ _ (fun (q580 : Oom.Miss false q575) => q573 q580) q590 :)
     have q595 := fun (q593 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.negSucc 0) (Oom.L (target c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ lo (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ _ _ _ rfl) q593)
     have q596 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.ofNat 4000) (Int.negSucc 3999) rfl
     have q597 := Oom.fuse_right _ _ _ _ _ _ q596 q141 (Int.ofNat 4) (Int.negSucc 3) rfl
     have q598 := Oom.fuse_right _ _ _ _ _ _ q597 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q599 := Oom.fuse_right _ _ _ _ _ _ q598 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q600 := Oom.fuse_right _ _ _ _ _ _ q599 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q601 := Oom.fuse_left _ _ _ _ _ _ q600 (Oom.L (target c)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q604 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.negSucc 3999) (Int.ofNat 4000) rfl
     have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q141 (Int.negSucc 3) (Int.ofNat 4) rfl
     have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 q347 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 (Oom.L (target c)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q612 := Oom.L (c.E / c.r ^ shield 4000)
     have q614 := fun (q611 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (target c)) (Oom.dot (Int.negSucc 0) q612 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q612 _ _ _ rfl) q611)
     let q616 := Oom.L (c.r ^ shield 4000)
     let q617 := Oom.L c.E
     let q619 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q616 Oom.dotZ)
     have q620 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
     have q621 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q620)
     have q622 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q620)
     have q623 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q622)
     have q624 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q620)
     have q625 := Binary.div (Binary.mul (Binary.pow c.h q620) q623) (Binary.pow 4 q624)
     have q626 := Binary.mul q621 (Oom.binary_eq _ _ (Scale.P_eq c) q625)
     have q627 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q620)
     have q629 := fun (q615 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q612 (Oom.dot (Int.ofNat 1) q616 (Oom.dot (Int.negSucc 0) q617 Oom.dotZ))))) (q618 : Oom.Miss false q619) => Oom.Laws.L_div_exact _ _ _ rfl
       (Oom.binary_eq _ _ (Scale.E_eq c) q626) (Binary.pow (shield 4000) q627) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q612 _ _ _ (@Oom.Order.step _ _ q617 q616 _ _ rfl) rfl) q615) q618
     have q630 := Oom.fuse_left _ _ _ _ _ _ q600 q617 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q631 := Oom.fuse_left _ _ _ _ _ _ q630 q616 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q612 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q634 := Oom.fuse_left _ _ _ _ _ _ q604 q141 (Int.negSucc 3) (Int.negSucc 3) rfl
     have q635 := Oom.fuse_left _ _ _ _ _ _ q634 q312 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q636 := Oom.fuse_left _ _ _ _ _ _ q635 q347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q637 := Oom.fuse_left _ _ _ _ _ _ q636 q555 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q638 := Oom.fuse_left _ _ _ _ _ _ q637 q617 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 q616 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q640 := Oom.fuse_both _ _ _ _ _ _ q639 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q641 := Oom.fuse_cancel _ _ _ _ _ _ q53 q141 (Int.negSucc 3) (Int.ofNat 4) rfl
     have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q617 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q648 := Oom.L (c.T * c.P)
     let q649 := Oom.dot (Int.negSucc 0) q648 Oom.dotZ
     have q651 := fun (q647 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q617 q649))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q648 q617 _ q649 rfl) q647)
     have q652 := Oom.fuse_right _ _ _ _ _ _ q47 q141 (Int.ofNat 4) (Int.negSucc 3) rfl
     have q653 := Oom.fuse_right _ _ _ _ _ _ q652 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q654 := Oom.fuse_right _ _ _ _ _ _ q653 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q655 := Oom.fuse_right _ _ _ _ _ _ q654 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q656 := Oom.fuse_left _ _ _ _ _ _ q655 q648 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q660 := Oom.L c.P
     have q664 := fun (q659 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q648 (Oom.dot (Int.negSucc 0) q660 (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))))) (q661 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))) (q662 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q660 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q648 _ _ _ (@Oom.Order.step _ _ _ q660 _ _ rfl) rfl) q659) q661 q662
     have q665 := Oom.fuse_left _ _ _ _ _ _ q653 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q666 := Oom.fuse_right _ _ _ _ _ _ q665 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q667 := Oom.fuse_right _ _ _ _ _ _ q666 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q668 := Oom.fuse_left _ _ _ _ _ _ q667 q660 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 q648 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q671 := Oom.fuse_left _ _ _ _ _ _ q641 q312 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q672 := Oom.fuse_left _ _ _ _ _ _ q671 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q673 := Oom.fuse_cancel _ _ _ _ _ _ q672 q347 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q660 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q679 := fun (q677 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.T) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
       (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q677)
     have q680 := Oom.fuse_right _ _ _ _ _ _ q47 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q681 := Oom.fuse_left _ _ _ _ _ _ q680 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q684 := Oom.fuse_cancel _ _ _ _ _ _ q53 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q687 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
     have q688 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q312 Oom.dotZ)) :) q687
     have q689 := Oom.fuse_pos _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q688
     have q690 := Oom.fuse_neg _ _ _ _ _ _ q683 rfl rfl rfl false false q689
     have q691 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q679 q690)
     have q692 := Oom.fuse_cancel _ _ _ _ _ _ q684 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q694 := Oom.fuse_pos _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q691
     let q696 := 2 ^ c.h
     let q697 := Oom.L (q696 * c.h / c.s ^ 4)
     let q698 := Oom.dot (Int.negSucc 0) q697 Oom.dotZ
     have q700 := fun (q695 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q660 q698))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q697 q660 _ q698 rfl) q695)
     have q701 := Oom.fuse_right _ _ _ _ _ _ q652 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q702 := Oom.fuse_right _ _ _ _ _ _ q701 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q703 := Oom.fuse_left _ _ _ _ _ _ q702 q697 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q660 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q706 := Oom.fuse_cancel _ _ _ _ _ _ q641 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q708 := Oom.fuse_cancel _ _ _ _ _ _ q707 q697 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q711 := Oom.L (c.s ^ 4)
     let q712 := Oom.L (q696 * c.h)
     let q713 := Oom.dot (Int.negSucc 0) q712 Oom.dotZ
     let q715 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q711 Oom.dotZ)
     have q717 := fun (q710 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q697 (Oom.dot (Int.ofNat 1) q711 q713)))) (q714 : Oom.Miss false q715) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
       (Binary.pow c.h q620) q623) (Binary.pow 4 q624) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q697 _ _ _ (@Oom.Order.step _ _ q712 q711 _ q713 rfl) rfl) q710) q714
     have q718 := Oom.fuse_left _ _ _ _ _ _ q702 q712 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q719 := Oom.fuse_left _ _ _ _ _ _ q718 q711 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q697 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q722 := Oom.fuse_left _ _ _ _ _ _ q641 q347 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q723 := Oom.fuse_left _ _ _ _ _ _ q722 q555 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q724 := Oom.fuse_left _ _ _ _ _ _ q723 q712 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 q711 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q727 := Oom.fuse_cancel _ _ _ _ _ _ q53 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q712 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q732 := Oom.dot (Int.negSucc 0) (Oom.L q696) Oom.dotZ
     have q736 := fun (q731 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q712 (Oom.dot (Int.negSucc 0) q555 q732)))) (q733 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q732)) (q734 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q555 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q712 _ _ _ (@Oom.Order.step _ _ _ q555 _ q732 rfl) rfl) q731) q733 q734
     have q737 := Oom.fuse_right _ _ _ _ _ _ q47 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q738 := Oom.fuse_left _ _ _ _ _ _ q737 (Oom.L q696) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q555 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q712 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q742 := Oom.fuse_neg _ _ _ _ _ _ q741 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q727 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_lo _ q696 rfl)))
     have q743 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
     have q744 := Oom.fuse_right _ _ _ _ _ _ q743 q277 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q312 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
     have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q747 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
     have q748 := Oom.fuse_right _ _ _ _ _ _ q747 q217 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
     have q749 := Oom.fuse_cancel _ _ _ _ _ _ q748 q277 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q751 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q752 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     have q753 := Oom.fuse_right _ _ _ _ _ _ q751 q141 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q752
     have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q217 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q756 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q757 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     have q758 := Oom.fuse_right _ _ _ _ _ _ q756 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q757
     have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q141 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q761 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q762 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     have q763 := Oom.fuse_right _ _ _ _ _ _ q761 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q762
     have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q59 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q766 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q46 q57)
     have q767 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q769 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q770 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q769
     have q771 := Oom.fuse_pos _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q772 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q106 q139)
     have q773 := Oom.fuse_pos _ _ _ _ _ _ q765 rfl rfl rfl false _ q771 q772
     have q774 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q183 q215)
     have q775 := Oom.fuse_pos _ _ _ _ _ _ q760 rfl rfl rfl false _ q773 q774
     have q776 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q265 q275)
     have q777 := Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl false _ q775 q776
     have q778 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q300 q310)
     have q779 := Oom.fuse_pos _ _ _ _ _ _ q750 rfl rfl rfl false _ q777 q778
     have q780 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q335 q345)
     have q781 := Oom.fuse_pos _ _ _ _ _ _ q746 rfl rfl rfl false _ q779 q780
     have q782 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q371 q381)
     have q783 := Oom.fuse_right _ _ _ _ _ _ q53 q312 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q786 := Oom.fuse_pos _ _ _ _ _ _ q785 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q781 q782
     have q787 := Oom.fuse_right _ _ _ _ _ _ q53 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 (Oom.L q696) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q789 := Oom.fuse_both _ _ _ _ _ _ q788 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q790 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q696) (Oom.dot (Int.negSucc 0) q347 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q696))
     have q791 := Oom.fuse_pos _ _ _ _ _ _ q789 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q786 q790
     let q792 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q712 (Oom.dot (Int.negSucc 0) q555 (Oom.dot (Int.negSucc 0) q347 Oom.dotZ)))
     have q793 := Oom.FM.Forward.constImp (Oom.Miss false q792) _ q791
     have q794 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
     have q795 := Oom.fuse_right _ _ _ _ _ _ q794 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 199999999999999999) rfl
     have q796 := Oom.fuse_cancel _ _ _ _ _ _ q795 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
     have q798 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000) (Int.ofNat 1)
     have q799 := Oom.fuse_right _ _ _ _ _ _ q798 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 199999999999999999999999999999999999999999999999999999) rfl
     have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q59 (Int.negSucc 199999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q802 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000000000000000000000000000000000000000) (Int.ofNat 200000000000000000000000000000000000000000000000000000000000000000000003)
     have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 q10 (Int.negSucc 199999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q804 := @Eq.refl ℤ (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002)
     have q805 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q804
     have q806 := Oom.fuse_pos _ _ _ _ _ _ q805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q807 := Oom.fuse_pos _ _ _ _ _ _ q801 rfl rfl rfl false _ q806 q772
     let q809 := Oom.L (shield 1000000000000000000 * c.dT)
     have q811 := fun (q808 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.negSucc 0) q809 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q809 q555 _ _ rfl) q808)
     have q812 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.negSucc 3999999999999999999) (Int.ofNat 4000000000000000000) rfl
     have q813 := Oom.fuse_left _ _ _ _ _ _ q812 q809 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q814 := Oom.fuse_cancel _ _ _ _ _ _ q813 q555 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
     have q820 := fun (q816 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q809 (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))))
       (q817 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q818 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
       (Oom.L c.dT) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q809 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q816) q817 q818
     have q821 := Oom.fuse_left _ _ _ _ _ _ q812 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q822 := Oom.fuse_left _ _ _ _ _ _ q821 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q823 := Oom.fuse_cancel _ _ _ _ _ _ q822 q809 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
     have q825 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.ofNat 4000000000000000000) (Int.negSucc 3999999999999999999) rfl
     have q826 := Oom.fuse_left _ _ _ _ _ _ q825 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 (Oom.L c.dT) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 59) (Int.ofNat 0) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
     let q830 := Oom.L (c.S ^ 4)
     have q832 := fun (q829 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.dT) (Oom.dot (Int.negSucc 0) q830 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dT_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q830 _ _ _ rfl) q829)
     have q833 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
     have q834 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
     have q835 := Oom.fuse_right _ _ _ _ _ _ q834 q59 (Int.negSucc 3999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q836 := Oom.fuse_left _ _ _ _ _ _ q835 (Oom.L c.S) (Int.negSucc 3) (Int.negSucc 0) rfl
     have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q830 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q841 := fun (q839 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
       (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q839)
     have q842 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS :))
     have q843 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q844 := Oom.fuse_cancel _ _ _ _ _ _ q843 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q846 := Oom.fuse_neg _ _ _ _ _ _ q845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q208
     have q847 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.negSucc 0) (Oom.V c.dS) Oom.dotZ))) :) _ q842 q846
     have q848 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q850 := Oom.fuse_pos _ _ _ _ _ _ q849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q847)
     have q851 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q852 := Oom.fuse_cancel _ _ _ _ _ _ q851 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q854 := Oom.fuse_neg _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q850
     have q855 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q841 q854)
     have q856 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q855
     have q859 := Oom.fuse_neg _ _ _ _ _ _ q838 rfl rfl rfl false false q858
     have q860 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q830 (Oom.dot (Int.negSucc 3) (Oom.L c.S) Oom.dotZ)))) _ q833 q859
     have q861 := Oom.fuse_cancel _ _ _ _ _ _ q825 q830 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q863 := Oom.fuse_pos _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q860)
     have q864 := Oom.fuse_left _ _ _ _ _ _ q812 q830 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q867 := Oom.fuse_neg _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q863
     have q868 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q832 q867)
     have q869 := Oom.fuse_pos _ _ _ _ _ _ q828 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q53 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1000000000000000000 (shield_eq 1000000000000000000) 59 (@Eq.refl Bool true)))) q868
     have q870 := Oom.fuse_neg _ _ _ _ _ _ q824 rfl rfl rfl false false q869
     have q871 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
     have q872 := Oom.fuse_cancel _ _ _ _ _ _ q871 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
     have q874 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
     have q875 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q874
     have q876 := Oom.fuse_pos _ _ _ _ _ _ q873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q875
     let q877 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q809 (Oom.dot (Int.negSucc 3999999999999999999) q59 Oom.dotZ))
     have q878 := Oom.FM.Forward.constImp (Oom.Miss false q877) _ q876
     have q879 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 1)
     have q880 := Oom.fuse_right _ _ _ _ _ _ q879 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
     have q881 := Oom.fuse_cancel _ _ _ _ _ _ q880 q59 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q882 := Oom.fuse_both _ _ _ _ _ _ q881 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q883 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
     have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 q10 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q885 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
     have q886 := Oom.fuse_both _ _ _ _ _ _ q884 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q885
     have q887 := Oom.fuse_pos _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q888 := Oom.fuse_pos _ _ _ _ _ _ q882 rfl rfl rfl false _ q887 q772
     have q889 := Oom.fuse_right _ _ _ _ _ _ q53 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 3999999999999999999) rfl
     have q890 := Oom.fuse_cancel _ _ _ _ _ _ q889 (Oom.L c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q891 := Oom.fuse_both _ _ _ _ _ _ q890 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q892 := Oom.fuse_pos _ _ _ _ _ _ q891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q888 q868
     have q893 := Oom.FM.Forward.constImp (Oom.Miss false q877) _ q892
     have q894 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q820 q870 q878 q893)
     have q895 := Oom.fuse_cancel _ _ _ _ _ _ q825 q809 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q896 := Oom.fuse_both _ _ _ _ _ _ q895 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q897 := Oom.fuse_pos _ _ _ _ _ _ q896 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q894
     have q898 := Oom.fuse_neg _ _ _ _ _ _ q815 rfl rfl rfl false false q897
     have q899 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q811 q898)
     have q900 := Oom.fuse_pos _ _ _ _ _ _ q797 rfl rfl rfl false _ q807 q899
     have q901 := Oom.FM.Forward.constImp (Oom.Miss false q792) _ q900
     have q902 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q736 q742 q793 q901)
     have q903 := Oom.fuse_pos _ _ _ _ _ _ q730 rfl rfl rfl true _ Oom.miss_zero q902
     have q904 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
     have q905 := Oom.fuse_right _ _ _ _ _ _ q834 q141 (Int.ofNat 4) (Int.negSucc 0) rfl
     let q906 := Oom.L c.s
     have q907 := Oom.fuse_left _ _ _ _ _ _ q905 q906 (Int.ofNat 4) (Int.ofNat 1) rfl
     have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 q711 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q910 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
     have q911 := Oom.fuse_right _ _ _ _ _ _ q47 q141 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q912 := Oom.fuse_left _ _ _ _ _ _ q911 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 q906 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q914 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q915 := Oom.fuse_cancel _ _ _ _ _ _ q53 q141 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q916 := Oom.fuse_cancel _ _ _ _ _ _ q915 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q918 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
     have q919 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q141 Oom.dotZ)) :) q918
     have q920 := Oom.fuse_pos _ _ _ _ _ _ q917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q919
     have q921 := Oom.fuse_neg _ _ _ _ _ _ q914 rfl rfl rfl false false q920
     have q922 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q906 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q910 q921
     have q923 := Oom.fuse_cancel _ _ _ _ _ _ q915 q906 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q925 := Oom.fuse_pos _ _ _ _ _ _ q924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q922)
     have q926 := Oom.fuse_neg _ _ _ _ _ _ q909 rfl rfl rfl false false q925
     have q927 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
     have q928 := Oom.fuse_right _ _ _ _ _ _ q927 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
     have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q141 (Int.negSucc 3) (Int.ofNat 1) rfl
     have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q931 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 1)
     have q932 := Oom.fuse_right _ _ _ _ _ _ q931 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 q59 (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q935 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 q10 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q937 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q938 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q937
     have q939 := Oom.fuse_pos _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q940 := Oom.fuse_pos _ _ _ _ _ _ q934 rfl rfl rfl true _ q939 q772
     have q941 := Oom.fuse_pos _ _ _ _ _ _ q930 rfl rfl rfl true _ q940 q774
     have q942 := Oom.fuse_cancel _ _ _ _ _ _ q652 q711 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q943 := Oom.fuse_both _ _ _ _ _ _ q942 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q944 := Oom.fuse_neg _ _ _ _ _ _ q943 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q941
     have q945 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q711 (Oom.dot (Int.ofNat 4) q906 Oom.dotZ)))) (Oom.Miss false q715) _ q904 q926 q944
     have q946 := Oom.fuse_pos _ _ _ _ _ _ q726 rfl rfl rfl true _ q903 (Oom.FM.Forward.toHolds _ _ q945)
     have q947 := Oom.fuse_neg _ _ _ _ _ _ q721 rfl rfl rfl false false q946
     have q948 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
     have q949 := Oom.fuse_right _ _ _ _ _ _ q834 q141 (Int.negSucc 3) (Int.ofNat 1) rfl
     have q950 := Oom.fuse_left _ _ _ _ _ _ q949 q906 (Int.negSucc 3) (Int.negSucc 0) rfl
     have q951 := Oom.fuse_cancel _ _ _ _ _ _ q950 q711 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q952 := Oom.fuse_both _ _ _ _ _ _ q951 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q955 := fun (q953 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q906 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q906 _ _ rfl) q953)
     have q956 := Oom.fuse_right _ _ _ _ _ _ q47 q141 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q957 := Oom.fuse_left _ _ _ _ _ _ q956 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q906 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q960 := Oom.fuse_cancel _ _ _ _ _ _ q53 q141 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q961 := Oom.fuse_cancel _ _ _ _ _ _ q960 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q962 := Oom.fuse_both _ _ _ _ _ _ q961 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q963 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
     have q964 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q141 Oom.dotZ)) :) q963
     have q965 := Oom.fuse_pos _ _ _ _ _ _ q962 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q964
     have q966 := Oom.fuse_neg _ _ _ _ _ _ q959 rfl rfl rfl false false q965
     have q967 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q955 q966)
     have q968 := Oom.fuse_cancel _ _ _ _ _ _ q960 q906 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q970 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q967
     have q971 := Oom.fuse_neg _ _ _ _ _ _ q952 rfl rfl rfl false false q970
     have q972 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q711 (Oom.dot (Int.negSucc 3) q906 Oom.dotZ)))) _ q948 q971
     have q973 := Oom.fuse_right _ _ _ _ _ _ q53 q141 (Int.negSucc 3) (Int.negSucc 3) rfl
     have q974 := Oom.fuse_cancel _ _ _ _ _ _ q973 q711 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q976 := Oom.fuse_pos _ _ _ _ _ _ q938 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q977 := Oom.fuse_pos _ _ _ _ _ _ q934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q976 q772
     have q978 := Oom.fuse_pos _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q977 q774
     have q979 := Oom.fuse_pos _ _ _ _ _ _ q975 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q978 (Oom.FM.Forward.toHolds _ _ q972)
     have q980 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q697 (Oom.dot (Int.negSucc 0) q555 (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.ofNat 4) q141 Oom.dotZ)))))) _ q979
     have q981 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q717 q947 q980)
     have q982 := Oom.fuse_pos _ _ _ _ _ _ q709 rfl rfl rfl true _ Oom.miss_zero q981
     have q983 := Oom.fuse_neg _ _ _ _ _ _ q705 rfl rfl rfl false false q982
     have q984 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q700 q983)
     have q985 := Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl true _ q694 q984
     have q986 := Oom.fuse_neg _ _ _ _ _ _ q670 rfl rfl rfl false false q985
     have q987 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q988 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     have q989 := Oom.fuse_right _ _ _ _ _ _ q987 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q988
     have q990 := Oom.fuse_cancel _ _ _ _ _ _ q989 q59 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q991 := Oom.fuse_both _ _ _ _ _ _ q990 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q992 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q994 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q995 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q994
     have q996 := Oom.fuse_pos _ _ _ _ _ _ q995 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q997 := Oom.fuse_pos _ _ _ _ _ _ q991 rfl rfl rfl false _ q996 q772
     have q998 := Oom.fuse_right _ _ _ _ _ _ q751 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q141 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1001 := Oom.fuse_pos _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q997 q774
     have q1002 := Oom.fuse_right _ _ _ _ _ _ q747 q141 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
     have q1003 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q217 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1004 := Oom.fuse_both _ _ _ _ _ _ q1003 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1005 := Oom.fuse_pos _ _ _ _ _ _ q1004 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1001 q776
     have q1006 := Oom.fuse_right _ _ _ _ _ _ q743 q217 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q277 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
     have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1009 := Oom.fuse_pos _ _ _ _ _ _ q1008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1005 q778
     have q1010 := Oom.fuse_right _ _ _ _ _ _ q53 q277 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1012 := Oom.fuse_both _ _ _ _ _ _ q1011 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1013 := Oom.fuse_pos _ _ _ _ _ _ q1012 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1009 q780
     have q1014 := Oom.fuse_right _ _ _ _ _ _ q53 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q1014 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1016 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1017 := Oom.fuse_pos _ _ _ _ _ _ q1016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1013 q691
     let q1018 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q648 (Oom.dot (Int.negSucc 0) q555 (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.negSucc 0) q312 (Oom.dot (Int.ofNat 4) q141 Oom.dotZ)))))
     have q1019 := Oom.FM.Forward.constImp (Oom.Miss false q1018) _ q1017
     have q1020 := Oom.fuse_right _ _ _ _ _ _ q53 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q1021 := Oom.fuse_right _ _ _ _ _ _ q1020 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1022 := Oom.fuse_right _ _ _ _ _ _ q1021 q555 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1023 := Oom.fuse_cancel _ _ _ _ _ _ q1022 q660 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1024 := Oom.fuse_both _ _ _ _ _ _ q1023 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1025 := Oom.fuse_left _ _ _ _ _ _ q889 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q1026 := Oom.fuse_left _ _ _ _ _ _ q1025 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q1029 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
     have q1030 := Oom.fuse_left _ _ _ _ _ _ q1029 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q1031 := Oom.fuse_left _ _ _ _ _ _ q1030 q141 (Int.ofNat 4) (Int.ofNat 1) rfl
     have q1032 := Oom.fuse_right _ _ _ _ _ _ q1031 q312 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q1032 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q1035 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000) (Int.ofNat 1)
     have q1036 := Oom.fuse_left _ _ _ _ _ _ q1035 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q1037 := Oom.fuse_left _ _ _ _ _ _ q1036 q141 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1038 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999)
     have q1039 := Oom.fuse_right _ _ _ _ _ _ q1037 q277 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999999) q1038
     have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q1039 q312 (Int.negSucc 249999999999999999) (Int.ofNat 1) rfl
     have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q1042 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000) (Int.ofNat 1)
     have q1043 := Oom.fuse_left _ _ _ _ _ _ q1042 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q1044 := Oom.fuse_left _ _ _ _ _ _ q1043 q141 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1045 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999)
     have q1046 := Oom.fuse_right _ _ _ _ _ _ q1044 q217 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999999999999999999999999) q1045
     have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q277 (Int.negSucc 249999999999999999999999999999999999) (Int.ofNat 1) rfl
     have q1048 := Oom.fuse_both _ _ _ _ _ _ q1047 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q1049 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q1050 := Oom.fuse_left _ _ _ _ _ _ q1049 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q1051 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998)
     have q1052 := Oom.fuse_both _ _ _ _ _ _ q1050 q141 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998) q1051
     have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q1052 q217 (Int.negSucc 249999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1054 := Oom.fuse_both _ _ _ _ _ _ q1053 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q1055 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 5)
     have q1056 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999999000000000000000000999999999999999999)
     have q1057 := Oom.fuse_both _ _ _ _ _ _ q1055 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000199999999999999999) q1056
     have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q141 (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 14))
     have q1060 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000200000000000000000) (Int.ofNat 1)
     have q1061 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999)
     have q1062 := Oom.fuse_right _ _ _ _ _ _ q1060 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) q1061
     have q1063 := Oom.fuse_cancel _ _ _ _ _ _ q1062 q59 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000199999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1064 := Oom.fuse_both _ _ _ _ _ _ q1063 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q1065 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000)
       (Int.ofNat 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
     have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q10 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q1067 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
     have q1068 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1067
     have q1069 := Oom.fuse_pos _ _ _ _ _ _ q1068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1064 rfl rfl rfl false _ q1069 q772
     have q1071 := Oom.fuse_pos _ _ _ _ _ _ q1059 rfl rfl rfl false _ q1070 q774
     have q1072 := Oom.fuse_pos _ _ _ _ _ _ q1054 rfl rfl rfl false _ q1071 q776
     have q1073 := Oom.fuse_pos _ _ _ _ _ _ q1048 rfl rfl rfl false _ q1072 q778
     have q1074 := Oom.fuse_pos _ _ _ _ _ _ q1041 rfl rfl rfl false _ q1073 q780
     have q1075 := Oom.fuse_pos _ _ _ _ _ _ q1034 rfl rfl rfl false _ q1074 q782
     have q1076 := Oom.fuse_pos _ _ _ _ _ _ q1028 rfl rfl rfl false _ q1075 q899
     have q1077 := Oom.fuse_pos _ _ _ _ _ _ q1024 rfl rfl rfl false _ q1076 q984
     have q1078 := Oom.FM.Forward.constImp (Oom.Miss false q1018) _ q1077
     have q1079 := Oom.FM.Forward.lift3 _ _ _ _ q664 q986 q1019 q1078
     have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q644 q648 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1082 := Oom.fuse_pos _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1079)
     have q1083 := Oom.fuse_neg _ _ _ _ _ _ q658 rfl rfl rfl false false q1082
     have q1084 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q651 q1083)
     have q1085 := Oom.fuse_pos _ _ _ _ _ _ q646 rfl rfl rfl true _ Oom.miss_zero q1084
     have q1086 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
     have q1087 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4000)
     have q1088 := Oom.fuse_right _ _ _ _ _ _ q1087 q59 (Int.ofNat 4000) (Int.negSucc 0) rfl
     let q1089 := Oom.L c.r
     have q1090 := Oom.fuse_left _ _ _ _ _ _ q1088 q1089 (Int.ofNat 4000) (Int.ofNat 1) rfl
     have q1091 := Oom.fuse_cancel _ _ _ _ _ _ q1090 q616 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1092 := Oom.fuse_both _ _ _ _ _ _ q1091 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1093 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
     have q1094 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1095 := Oom.fuse_left _ _ _ _ _ _ q1094 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1095 q1089 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1101 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
     have q1102 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q59 Oom.dotZ)) :) q1101
     have q1103 := Oom.fuse_pos _ _ _ _ _ _ q1100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1102
     have q1104 := Oom.fuse_neg _ _ _ _ _ _ q1097 rfl rfl rfl false false q1103
     have q1105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1089 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ q1093 q1104
     have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1098 q1089 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1108 := Oom.fuse_pos _ _ _ _ _ _ q1107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1105)
     have q1109 := Oom.fuse_neg _ _ _ _ _ _ q1092 rfl rfl rfl false false q1108
     have q1110 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000) (Int.ofNat 1)
     have q1111 := Oom.fuse_right _ _ _ _ _ _ q1110 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999) rfl
     have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1111 q59 (Int.negSucc 3999) (Int.ofNat 1) rfl
     have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1114 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000001)
     have q1115 := Oom.fuse_cancel _ _ _ _ _ _ q1114 q10 (Int.negSucc 3999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1116 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000)
     have q1117 := Oom.fuse_both _ _ _ _ _ _ q1115 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1116
     have q1118 := Oom.fuse_pos _ _ _ _ _ _ q1117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q1119 := Oom.fuse_pos _ _ _ _ _ _ q1113 rfl rfl rfl true _ q1118 q772
     have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q596 q616 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1122 := Oom.fuse_neg _ _ _ _ _ _ q1121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1119
     have q1123 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q616 (Oom.dot (Int.ofNat 4000) q1089 Oom.dotZ)))) (Oom.Miss false q619) _ q1086 q1109 q1122
     have q1124 := Oom.fuse_pos _ _ _ _ _ _ q640 rfl rfl rfl true _ q1085 (Oom.FM.Forward.toHolds _ _ q1123)
     have q1125 := Oom.fuse_neg _ _ _ _ _ _ q633 rfl rfl rfl false false q1124
     have q1126 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
     have q1127 := Oom.fuse_right _ _ _ _ _ _ q1087 q59 (Int.negSucc 3999) (Int.ofNat 1) rfl
     have q1128 := Oom.fuse_left _ _ _ _ _ _ q1127 q1089 (Int.negSucc 3999) (Int.negSucc 0) rfl
     have q1129 := Oom.fuse_cancel _ _ _ _ _ _ q1128 q616 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1130 := Oom.fuse_both _ _ _ _ _ _ q1129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1133 := fun (q1131 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1089 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1089 _ _ rfl) q1131)
     have q1134 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1135 := Oom.fuse_left _ _ _ _ _ _ q1134 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 q1089 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1139 := Oom.fuse_cancel _ _ _ _ _ _ q1138 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1140 := Oom.fuse_both _ _ _ _ _ _ q1139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1141 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
     have q1142 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) q59 Oom.dotZ)) :) q1141
     have q1143 := Oom.fuse_pos _ _ _ _ _ _ q1140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1142
     have q1144 := Oom.fuse_neg _ _ _ _ _ _ q1137 rfl rfl rfl false false q1143
     have q1145 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1133 q1144)
     have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q1138 q1089 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1148 := Oom.fuse_pos _ _ _ _ _ _ q1147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1145
     have q1149 := Oom.fuse_neg _ _ _ _ _ _ q1130 rfl rfl rfl false false q1148
     have q1150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q616 (Oom.dot (Int.negSucc 3999) q1089 Oom.dotZ)))) _ q1126 q1149
     have q1151 := Oom.fuse_right _ _ _ _ _ _ q53 q59 (Int.negSucc 3999) (Int.negSucc 3999) rfl
     have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q1151 q616 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1153 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1154 := Oom.fuse_pos _ _ _ _ _ _ q1117 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q1155 := Oom.fuse_pos _ _ _ _ _ _ q1113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1154 q772
     have q1156 := Oom.fuse_pos _ _ _ _ _ _ q1153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1155 (Oom.FM.Forward.toHolds _ _ q1150)
     have q1157 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q612 q574))) _ q1156
     have q1158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q629 q1125 q1157)
     have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q608 q612 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1160 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1161 := Oom.fuse_pos _ _ _ _ _ _ q1160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1158
     have q1162 := Oom.fuse_left _ _ _ _ _ _ q600 q612 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1162 (Oom.L (target c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1164 := Oom.fuse_both _ _ _ _ _ _ q1163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1165 := Oom.fuse_neg _ _ _ _ _ _ q1164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1161
     have q1166 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q614 q1165)
     have q1167 := Oom.fuse_pos _ _ _ _ _ _ q610 rfl rfl rfl true _ Oom.miss_zero q1166
     have q1168 := Oom.fuse_neg _ _ _ _ _ _ q603 rfl rfl rfl false false q1167
     let q1170 := Oom.L q5
     let q1171 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1170 Oom.dotZ)
     let q1173 := Oom.dot (Int.ofNat 1) q1170 q577
     let q1174 := Oom.dot (Int.ofNat 1) Oom.dotU q1173
     have q1180 := Oom.fuse_left _ _ _ _ _ _ q53 q59 (Int.ofNat 6) (Int.ofNat 6) rfl
     have q1181 := Oom.fuse_left _ _ _ _ _ _ q1180 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1181 q1170 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
     have q1186 := fun (q1169 : Oom.Miss false q1171 → Oom.Miss false q474 → False) (q1172 : Oom.Miss false q474 → Oom.Miss true q1174 → False) (q1175 : Oom.Miss false q474) (q1176 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q577)) =>
       have q1178 := (fun (q1177 : Oom.Miss false q1171) => q1169 q1177 q1175 :); have q1185 := (fun (q1179 : Oom.Holds false q1171) => have q1184 := (Oom.fuse_pos _ _ _ _ _ _ q1183 rfl rfl rfl true _ q1176 q1179 :);
       (q1172 q1175 q1184 :) :); (Oom.pivot _ _ q1178 q1185 :)
     have q1187 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5))
     let q1189 := Oom.L (q4 * (tax + 1))
     let q1190 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1189 Oom.dotZ)
     let q1192 := Oom.dot (Int.ofNat 1) q1189 Oom.dotZ
     have q1200 := fun (q1188 : Oom.Miss false q1190 → Oom.Miss false q474 → False) (q1191 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q1192) → Oom.Miss true q1174 → False) (q1193 : Oom.Miss false q474) (q1194 : Oom.Miss true q1174) =>
       have q1196 := (fun (q1195 : Oom.Miss false q1190) => q1188 q1195 q1193 :); have q1199 := (fun (q1197 : Oom.Holds false q1190) => q1191 (@Oom.fuse_pos _ _ _ _ q1190 _ (@Oom.fuse_both _ _ _ q1192 _ _
       (@Oom.fuse_cancel _ _ _ _ _ _ q53 q1189 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
       (Int.negSucc 0) rfl) q1197) q1194 :); (Oom.pivot _ _ q1196 q1199 :)
     have q1201 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q4 * (tax + 1)))
     let q1203 := Oom.L q7
     let q1204 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1203 Oom.dotZ)
     have q1213 := fun (q1202 : Oom.Miss false q1204 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q1192) → False) (q1205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
       (Int.ofNat 1) q1203 Oom.dotZ)) → Oom.Miss true q1174 → False) (q1206 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q1192)) (q1207 : Oom.Miss true q1174) => have q1209 := (fun (q1208 : Oom.Miss false q1204) => q1202 q1208 q1206 :);
       have q1212 := (fun (q1210 : Oom.Holds false q1204) => q1205 (@Oom.fuse_pos _ _ _ _ q1204 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q53 q1203 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1210) q1207 :); (Oom.pivot _ _ q1209 q1212 :)
     have q1214 := And.left (And.right (@Oom.Laws.L_mulRow_up _ q6 q7 rfl))
     let q1216 := Oom.L q8
     let q1217 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1216 (Oom.dot (Int.ofNat 1) q1170 Oom.dotZ))
     let q1219 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1216 q577)
     have q1225 := Oom.fuse_right _ _ _ _ _ _ q1181 q1170 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1226 := Oom.fuse_cancel _ _ _ _ _ _ q1225 q1216 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1227 := Oom.fuse_both _ _ _ _ _ _ q1226 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1230 := fun (q1215 : Oom.Miss false q1217 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1203 Oom.dotZ)) → False) (q1218 : Oom.Miss true q1219 → False) (q1220 : Oom.Miss false (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1203 Oom.dotZ))) (q1221 : Oom.Miss true q1174) => have q1223 := (fun (q1222 : Oom.Miss false q1217) => q1215 q1222 q1220 :); have q1229 := (fun (q1224 : Oom.Holds false q1217) =>
       have q1228 := (Oom.fuse_pos _ _ _ _ _ _ q1227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1221 q1224 :); (q1218 q1228 :) :); (Oom.pivot _ _ q1223 q1229 :)
     have q1231 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
     have q1235 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.ofNat 6) (Int.negSucc 5) rfl
     have q1236 := Oom.fuse_right _ _ _ _ _ _ q1235 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1237 := Oom.fuse_left _ _ _ _ _ _ q1236 (Oom.L (slack c x)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1238 := Oom.fuse_cancel _ _ _ _ _ _ q1237 q1216 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1239 := Oom.fuse_both _ _ _ _ _ _ q1238 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.negSucc 5) (Int.ofNat 6) rfl
     have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1241 (Oom.L (slack c x)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q1245 := Oom.L (x / c.r ^ 6)
     have q1246 := Oom.eq_le _ (slack c x) (@Eq.refl ℕ (x / c.r ^ 6 :))
     have q1248 := fun (q1244 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (slack c x)) (Oom.dot (Int.negSucc 0) q1245 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1246 (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q1245 _ _ _ rfl) q1244)
     let q1250 := Oom.L (c.r ^ 6)
     let q1252 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1250 Oom.dotZ)
     have q1253 := Oom.Laws.L_div_lo _ _ _ (@Eq.refl ℕ (x / c.r ^ 6 :))
     have q1255 := fun (q1249 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1245 (Oom.dot (Int.ofNat 1) q1250 (Oom.dot (Int.negSucc 0) (Oom.L x) Oom.dotZ))))) (q1251 : Oom.Miss false q1252) => And.left q1253
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1245 _ _ _ (@Oom.Order.step _ _ _ q1250 _ _ rfl) rfl) q1249) q1251
     have q1256 := Oom.fuse_cancel _ _ _ _ _ _ q1235 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1257 := Oom.fuse_left _ _ _ _ _ _ q1256 q1250 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1258 := Oom.fuse_cancel _ _ _ _ _ _ q1257 q1245 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1259 := Oom.fuse_both _ _ _ _ _ _ q1258 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1260 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ 6 :)) _ (@Eq.refl ℕ 6) (@Eq.refl Bool true)
     have q1261 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 6)
     have q1262 := Oom.fuse_right _ _ _ _ _ _ q1261 q59 (Int.ofNat 6) (Int.negSucc 0) rfl
     have q1263 := Oom.fuse_left _ _ _ _ _ _ q1262 q1089 (Int.ofNat 6) (Int.ofNat 1) rfl
     have q1264 := Oom.fuse_cancel _ _ _ _ _ _ q1263 q1250 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1265 := Oom.fuse_both _ _ _ _ _ _ q1264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1266 := Oom.fuse_neg _ _ _ _ _ _ q1265 rfl rfl rfl false false q1108
     have q1267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 1)
     have q1268 := Oom.fuse_right _ _ _ _ _ _ q1267 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 5999999999999999999999999999999999999) rfl
     have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 q59 (Int.negSucc 5) (Int.ofNat 1) rfl
     have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6000000000000000000000000000000000000) (Int.ofNat 6000000000000000000000000000000000000000000000000000001)
     have q1272 := Oom.fuse_cancel _ _ _ _ _ _ q1271 q10 (Int.negSucc 5999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1273 := @Eq.refl ℤ (Int.negSucc 6000000000000000000000000000000000000000000000000000000)
     have q1274 := Oom.fuse_both _ _ _ _ _ _ q1272 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1273
     have q1275 := Oom.fuse_pos _ _ _ _ _ _ q1274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q1276 := Oom.fuse_pos _ _ _ _ _ _ q1270 rfl rfl rfl true _ q1275 q772
     have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q1235 q1250 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1279 := Oom.fuse_neg _ _ _ _ _ _ q1278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1276
     have q1280 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1250 (Oom.dot (Int.ofNat 6) q1089 Oom.dotZ)))) (Oom.Miss false q1252) _ q1260 q1266 q1279
     have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1240 q1250 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1283 := Oom.fuse_pos _ _ _ _ _ _ q1282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1280)
     have q1284 := Oom.fuse_neg _ _ _ _ _ _ q1259 rfl rfl rfl false false q1283
     have q1285 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 6 :)) _ (@Eq.refl ℕ 6) (@Eq.refl Bool true)
     have q1286 := Oom.fuse_right _ _ _ _ _ _ q1261 q59 (Int.negSucc 5) (Int.ofNat 1) rfl
     have q1287 := Oom.fuse_left _ _ _ _ _ _ q1286 q1089 (Int.negSucc 5) (Int.negSucc 0) rfl
     have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q1250 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1290 := Oom.fuse_neg _ _ _ _ _ _ q1289 rfl rfl rfl false false q1148
     have q1291 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1250 (Oom.dot (Int.negSucc 5) q1089 Oom.dotZ)))) _ q1285 q1290
     have q1292 := Oom.fuse_right _ _ _ _ _ _ q53 q59 (Int.negSucc 5) (Int.negSucc 5) rfl
     have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1250 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1294 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1274 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q766
     have q1296 := Oom.fuse_pos _ _ _ _ _ _ q1270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1295 q772
     have q1297 := Oom.fuse_pos _ _ _ _ _ _ q1294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1296 (Oom.FM.Forward.toHolds _ _ q1291)
     have q1298 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1245 q577))) _ q1297
     have q1299 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1255 q1284 q1298)
     have q1300 := Oom.fuse_cancel _ _ _ _ _ _ q1241 q1245 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1301 := Oom.fuse_both _ _ _ _ _ _ q1300 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1302 := Oom.fuse_pos _ _ _ _ _ _ q1301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1299
     have q1303 := Oom.fuse_left _ _ _ _ _ _ q1236 q1245 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q1303 (Oom.L (slack c x)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1305 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1306 := Oom.fuse_neg _ _ _ _ _ _ q1305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1302
     have q1307 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1248 q1306)
     have q1308 := Oom.fuse_pos _ _ _ _ _ _ q1243 rfl rfl rfl true _ Oom.miss_zero q1307
     have q1309 := Oom.fuse_neg _ _ _ _ _ _ q1239 rfl rfl rfl true true q1308
     have q1326 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1901)
     have q1327 := Oom.fuse_cancel _ _ _ _ _ _ q1326 (Oom.L (shield 1000000)) (Int.negSucc 99) (Int.ofNat 1) rfl
     have q1328 := Oom.fuse_both _ _ _ _ _ _ q1327 Oom.dotU (Int.negSucc 0) (Int.negSucc 18) (Int.negSucc 0) rfl
     have q1330 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
     have q1331 := Oom.fuse_left _ _ _ _ _ _ q1330 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1332 := Oom.fuse_left _ _ _ _ _ _ q1331 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q1333 := Oom.fuse_left _ _ _ _ _ _ q1332 q141 (Int.ofNat 400) (Int.ofNat 400) rfl
     have q1334 := Oom.fuse_left _ _ _ _ _ _ q1333 q217 (Int.negSucc 1998) (Int.negSucc 1998) rfl
     have q1335 := Oom.fuse_left _ _ _ _ _ _ q1334 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1336 := Oom.fuse_cancel _ _ _ _ _ _ q1335 (Oom.L (shield 1000000)) (Int.negSucc 99) (Int.ofNat 1) rfl
     have q1337 := Oom.fuse_both _ _ _ _ _ _ q1336 Oom.dotU (Int.ofNat 2) (Int.negSucc 18) (Int.negSucc 1897) rfl
     have q1340 := Oom.fuse_left _ _ _ _ _ _ q1333 q217 (Int.negSucc 1997) (Int.negSucc 1997) rfl
     have q1341 := Oom.fuse_left _ _ _ _ _ _ q1340 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1342 := Oom.fuse_cancel _ _ _ _ _ _ q1341 (Oom.L (shield 1000000)) (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1343 := Oom.fuse_both _ _ _ _ _ _ q1342 Oom.dotU (Int.ofNat 3) (Int.negSucc 18) (Int.negSucc 1896) rfl
     have q1347 := fun (q1315 : Oom.Miss false (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ)) → False) (q1316 : Oom.Miss true q386 → Oom.Miss true q351 → Oom.Miss true q476 → Oom.Miss false
       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L (shield 1000000)) Oom.dotZ)) → Oom.Miss true q388 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L
       (shield 1000000)) q389)) → Oom.Miss true q390 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L (shield 1000000)) q391)) → False) (q1317 : Oom.Miss true q386) (q1318 : Oom.Miss true q351)
       (q1319 : Oom.Miss true q476) (q1320 : Oom.Miss true q388) (q1321 : Oom.Miss true q390) (q1322 : Oom.Miss true q392) => have q1324 := (fun (q1323 : Oom.Miss false (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
       (shield 1000000)) Oom.dotZ))) => q1315 q1323 :); have q1338 := (Oom.weaken true true (Int.negSucc 1897) (Int.ofNat 2) q389 rfl q1321 :); have q1346 := (fun (q1325 : Oom.Holds false (Oom.dot (Int.negSucc 18) Oom.dotU (Oom.dot
       (Int.ofNat 1) (Oom.L (shield 1000000)) Oom.dotZ))) => have q1329 := (Oom.fuse_pos _ _ _ _ _ _ q1328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1325 :);
       have q1339 := (Oom.fuse_pos _ _ _ _ _ _ q1337 rfl rfl rfl true _ q1338 q1325 :); have q1344 := (Oom.fuse_pos _ _ _ _ _ _ q1343 rfl rfl rfl true _ q1322 q1325 :); (q1316 q1317 q1318 q1319 q1329 q1320 q1339 q1321 q1344 :) :);
       (Oom.pivot _ _ q1324 q1346 :)
     let q1349 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L τ) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000)) Oom.dotZ))
     let q1351 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L τ) Oom.dotZ)
     have q1363 := Oom.fuse_right _ _ _ _ _ _ q1330 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 99) rfl
     have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1363 (Oom.L τ) (Int.negSucc 99) (Int.ofNat 1) rfl
     have q1365 := Oom.fuse_both _ _ _ _ _ _ q1364 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1367 := Oom.fuse_right _ _ _ _ _ _ q1335 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 99) rfl
     have q1368 := Oom.fuse_cancel _ _ _ _ _ _ q1367 (Oom.L τ) (Int.negSucc 99) (Int.ofNat 1) rfl
     have q1369 := Oom.fuse_both _ _ _ _ _ _ q1368 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
     have q1371 := Oom.fuse_right _ _ _ _ _ _ q1341 (Oom.L (shield 1000000)) (Int.negSucc 0) (Int.negSucc 99) rfl
     have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1371 (Oom.L τ) (Int.negSucc 99) (Int.ofNat 1) rfl
     have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
     have q1377 := fun (q1348 : Oom.Miss false q1349 → False) (q1350 : Oom.Miss true q386 → Oom.Miss true q351 → Oom.Miss true q476 → Oom.Miss false q1351 → Oom.Miss true q388 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
       (Int.negSucc 99) (Oom.L τ) q389)) → Oom.Miss true q390 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L τ) q391)) → False) (q1352 : Oom.Miss true q386) (q1353 : Oom.Miss true q351)
       (q1354 : Oom.Miss true q476) (q1355 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L (shield 1000000)) Oom.dotZ))) (q1356 : Oom.Miss true q388) (q1357 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
       (Oom.dot (Int.negSucc 99) (Oom.L (shield 1000000)) q389))) (q1358 : Oom.Miss true q390) (q1359 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L (shield 1000000)) q391))) => have q1361 := (fun
       (q1360 : Oom.Miss false q1349) => q1348 q1360 :); have q1376 := (fun (q1362 : Oom.Holds false q1349) => have q1366 := (Oom.fuse_pos _ _ _ _ _ _ q1365 (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) false _ q1355 q1362 :); have q1370 := (Oom.fuse_pos _ _ _ _ _ _ q1369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1357 q1362 :); have q1374 := (Oom.fuse_pos _ _ _ _ _ _ q1373
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1359 q1362 :); (q1350 q1352 q1353 q1354 q1366 q1356 q1370 q1358 q1374 :) :); (Oom.pivot _ _ q1361 q1376 :)
     have q1380 := fun (q1378 : Oom.Miss false q1349) => Oom.Laws.L_leRow _ _ ample (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1378)
     let q1383 := Oom.dot (Int.ofNat 400) q141 q144
     let q1384 := Oom.dot (Int.negSucc 1999) q217 q1383
     let q1385 := Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.ofNat 1) q383 q1384)
     let q1386 := Oom.dot (Int.ofNat 1) Oom.dotU q1385
     let q1387 := Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 1998) q217 q1383)
     let q1388 := Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.negSucc 99) (Oom.L τ) q1387)
     let q1389 := Oom.dot (Int.ofNat 2) Oom.dotU q1388
     let q1390 := Oom.dot (Int.ofNat 1) q442 q1387
     let q1391 := Oom.dot (Int.ofNat 2) Oom.dotU q1390
     let q1392 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.negSucc 99) (Oom.L τ) (Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 1997) q217 q1383))))
     have q1403 := Oom.fuse_left _ _ _ _ _ _ q400 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q1404 := Oom.fuse_left _ _ _ _ _ _ q1403 q141 (Int.ofNat 400) (Int.ofNat 400) rfl
     have q1405 := Oom.fuse_left _ _ _ _ _ _ q1404 q217 (Int.negSucc 1999) (Int.negSucc 1999) (@Eq.refl ℤ (Int.negSucc 1999))
     have q1406 := Oom.fuse_left _ _ _ _ _ _ q1405 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q1406 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1408 := Oom.fuse_both _ _ _ _ _ _ q1407 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1410 := Oom.fuse_left _ _ _ _ _ _ q1404 q217 (Int.negSucc 1998) (Int.negSucc 1998) rfl
     have q1411 := Oom.fuse_left _ _ _ _ _ _ q1410 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1412 := Oom.fuse_left _ _ _ _ _ _ q1411 (Oom.L τ) (Int.negSucc 99) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
     have q1413 := Oom.fuse_cancel _ _ _ _ _ _ q1412 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1414 := Oom.fuse_both _ _ _ _ _ _ q1413 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1411 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q1419 := Oom.fuse_left _ _ _ _ _ _ q1404 q217 (Int.negSucc 1997) (Int.negSucc 1997) rfl
     have q1420 := Oom.fuse_left _ _ _ _ _ _ q1419 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1421 := Oom.fuse_left _ _ _ _ _ _ q1420 (Oom.L τ) (Int.negSucc 99) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
     have q1422 := Oom.fuse_cancel _ _ _ _ _ _ q1421 q442 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1423 := Oom.fuse_both _ _ _ _ _ _ q1422 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
     have q1428 := fun (q1381 : Oom.Miss false q445 → False)
       (q1382 : Oom.Miss true q386 → Oom.Miss true q351 → Oom.Miss true q476 → Oom.Miss false q1351 → Oom.Miss true q1386 → Oom.Miss true q1389 → Oom.Miss true q1391 → Oom.Miss true q1392 → False) (q1393 : Oom.Miss true q386)
       (q1394 : Oom.Miss true q351) (q1395 : Oom.Miss true q476) (q1396 : Oom.Miss false q1351) (q1397 : Oom.Miss true q388) (q1398 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L τ) q389)))
       (q1399 : Oom.Miss true q390) (q1400 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 99) (Oom.L τ) q391))) => have q1426 := (fun (q1402 : Oom.Holds false q445) =>
       have q1409 := (Oom.fuse_pos _ _ _ _ _ _ q1408 rfl rfl rfl true _ q1397 q1402 :); have q1415 := (Oom.fuse_pos _ _ _ _ _ _ q1414 rfl rfl rfl true _ q1398 q1402 :); have q1418 := (Oom.fuse_pos _ _ _ _ _ _ q1417 (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1399 q1402 :); have q1424 := (Oom.fuse_pos _ _ _ _ _ _ q1423 rfl rfl rfl true _ q1400 q1402 :); (q1382 q1393 q1394 q1395 q1396 q1409 q1415 q1418 q1424 :) :);
       (Oom.pivot _ _ (fun (q1401 : Oom.Miss false q445) => q1381 q1401) q1426 :)
     let q1431 := Oom.dot (Int.ofNat 1) Oom.dotU q496
     have q1442 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1447 := fun (q1429 : Oom.Miss false q493 → False)
       (q1430 : Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q476 → Oom.Miss false q1351 → Oom.Miss true q1386 → Oom.Miss true q1389 → Oom.Miss true q1391 → Oom.Miss true q1392 → False) (q1432 : Oom.Miss true q386)
       (q1433 : Oom.Miss true q351) (q1434 : Oom.Miss true q476) (q1435 : Oom.Miss false q1351) (q1436 : Oom.Miss true q1386) (q1437 : Oom.Miss true q1389) (q1438 : Oom.Miss true q1391) (q1439 : Oom.Miss true q1392) => have q1445 := (fun
       (q1441 : Oom.Holds false q493) => have q1443 := (Oom.fuse_pos _ _ _ _ _ _ q1442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1433 q1441 :); (q1430 q1432 q1443 q1434 q1435 q1436 q1437 q1438 q1439 :) :);
       (Oom.pivot _ _ (fun (q1440 : Oom.Miss false q493) => q1429 q1440) q1445 :)
     let q1449 := Oom.dot (Int.ofNat 1) q217 Oom.dotZ
     let q1450 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L tax) q1449)
     let q1452 := Oom.dot (Int.ofNat 1) (Oom.L tax) q1385
     let q1453 := Oom.dot (Int.ofNat 2) Oom.dotU q1452
     let q1454 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L tax) q1388)
     have q1466 := Oom.fuse_left _ _ _ _ _ _ q359 q141 (Int.ofNat 400) (Int.ofNat 400) rfl
     have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 q217 (Int.negSucc 1999) (Int.ofNat 1) (Int.negSucc 1998) rfl
     have q1468 := Oom.fuse_left _ _ _ _ _ _ q1467 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1469 := Oom.fuse_left _ _ _ _ _ _ q1468 q442 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 (Oom.L tax) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q1473 := Oom.fuse_both _ _ _ _ _ _ q1466 q217 (Int.negSucc 1998) (Int.ofNat 1) (Int.negSucc 1997) rfl
     have q1474 := Oom.fuse_left _ _ _ _ _ _ q1473 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1475 := Oom.fuse_left _ _ _ _ _ _ q1474 (Oom.L τ) (Int.negSucc 99) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
     have q1476 := Oom.fuse_left _ _ _ _ _ _ q1475 q442 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1477 := Oom.fuse_cancel _ _ _ _ _ _ q1476 (Oom.L tax) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1478 := Oom.fuse_both _ _ _ _ _ _ q1477 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
     have q1482 := fun (q1448 : Oom.Miss false q1450 → False)
       (q1451 : Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q476 → Oom.Miss false q1351 → Oom.Miss true q1386 → Oom.Miss true q1389 → Oom.Miss true q1453 → Oom.Miss true q1454 → False) (q1455 : Oom.Miss true q386)
       (q1456 : Oom.Miss true q1431) (q1457 : Oom.Miss true q476) (q1458 : Oom.Miss false q1351) (q1459 : Oom.Miss true q1386) (q1460 : Oom.Miss true q1389) (q1461 : Oom.Miss true q1391) (q1462 : Oom.Miss true q1392) => have q1464 := (fun
       (q1463 : Oom.Miss false q1450) => q1448 q1463 :); have q1481 := (fun (q1465 : Oom.Holds false q1450) => have q1472 := (Oom.fuse_pos _ _ _ _ _ _ q1471 rfl rfl rfl true _ q1461 q1465 :);
       have q1479 := (Oom.fuse_pos _ _ _ _ _ _ q1478 rfl rfl rfl true _ q1462 q1465 :); (q1451 q1455 q1456 q1457 q1458 q1459 q1460 q1472 q1479 :) :); (Oom.pivot _ _ q1464 q1481 :)
     let q1484 := Oom.dot (Int.negSucc 0) (Oom.L tax) Oom.dotZ
     let q1485 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q515 q1484)
     have q1491 := Oom.fuse_left _ _ _ _ _ _ q53 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1492 := Oom.fuse_right _ _ _ _ _ _ q1491 (Oom.L tax) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1493 := Oom.fuse_cancel _ _ _ _ _ _ q1492 q515 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1494 := Oom.fuse_both _ _ _ _ _ _ q1493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1497 := fun (q1483 : Oom.Miss false q1485 → False) (q1486 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q515 q1449)) → False) (q1487 : Oom.Miss false q1450) => have q1489 := (fun
       (q1488 : Oom.Miss false q1485) => q1483 q1488 :); have q1496 := (fun (q1490 : Oom.Holds false q1485) => have q1495 := (Oom.fuse_pos _ _ _ _ _ _ q1494 rfl rfl rfl false _ q1487 q1490 :); (q1486 q1495 :) :);
       (Oom.pivot _ _ q1489 q1496 :)
     have q1500 := fun (q1498 : Oom.Miss false q1485) => Oom.Laws.L_leRow _ _ htax (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q515 _ q1484 rfl) q1498)
     have q1501 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
     have q1502 := Oom.fuse_right _ _ _ _ _ _ q47 q217 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1503 := Oom.fuse_left _ _ _ _ _ _ q1502 q492 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1504 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q515 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1505 := Oom.fuse_both _ _ _ _ _ _ q1504 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1506 := Oom.fuse_cancel _ _ _ _ _ _ q53 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q492 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1509 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
     have q1510 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q492 q1449)) q1509
     have q1511 := Oom.fuse_pos _ _ _ _ _ _ q1508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1510
     have q1512 := Oom.fuse_neg _ _ _ _ _ _ q1505 rfl rfl rfl false false q1511
     have q1513 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q515 (Oom.dot (Int.ofNat 1) q492 Oom.dotZ)))) _ q1501 q1512
     let q1515 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L tax) Oom.dotZ)
     let q1517 := Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L tax) q424)
     let q1518 := Oom.dot (Int.ofNat 0) Oom.dotU q1484
     have q1531 := Oom.fuse_left _ _ _ _ _ _ q53 q383 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1532 := Oom.fuse_cancel _ _ _ _ _ _ q1531 (Oom.L tax) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1533 := Oom.fuse_both _ _ _ _ _ _ q1532 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
     have q1535 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.L tax) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1536 := Oom.fuse_both _ _ _ _ _ _ q1535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1539 := fun (q1514 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q476 → Oom.Miss false q1351 → Oom.Miss true q1386 → Oom.Miss true q1389 → False)
       (q1516 : Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q1517 → Oom.Miss false q1351 → Oom.Miss true q1453 → Oom.Miss true q1454 → Oom.Miss true q1518 → False) (q1519 : Oom.Miss true q386) (q1520 : Oom.Miss true q1431)
       (q1521 : Oom.Miss true q476) (q1522 : Oom.Miss false q1351) (q1523 : Oom.Miss true q1386) (q1524 : Oom.Miss true q1389) (q1525 : Oom.Miss true q1453) (q1526 : Oom.Miss true q1454) => have q1528 := (fun
       (q1527 : Oom.Miss false q1515) => q1514 q1527 q1519 q1520 q1521 q1522 q1523 q1524 :); have q1530 := (Oom.weaken true true (Int.negSucc 1) (Int.negSucc 0) q424 rfl q1521 :); have q1538 := (fun (q1529 : Oom.Holds false q1515) =>
       have q1534 := (Oom.fuse_pos _ _ _ _ _ _ q1533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1530 q1529 :); have q1537 := (Oom.fuse_pos _ _ _ _ _ _ q1536 rfl rfl rfl true _ Oom.miss_zero q1529 :);
       (q1516 q1519 q1520 q1534 q1522 q1525 q1526 q1537 :) :); (Oom.pivot _ _ q1528 q1538 :)
     let q1541 := Oom.L (τ ^ shield 100)
     let q1542 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1541 (Oom.dot (Int.negSucc 99) (Oom.L τ) Oom.dotZ))
     let q1544 := Oom.dot (Int.negSucc 0) q1541 Oom.dotZ
     let q1545 := Oom.dot (Int.negSucc 0) Oom.dotU q1544
     let q1546 := Oom.dot (Int.negSucc 0) q1541 q1390
     have q1557 := Oom.fuse_right _ _ _ _ _ _ q53 (Oom.L τ) (Int.negSucc 99) (Int.negSucc 99) rfl
     have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q1541 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1561 := Oom.fuse_left _ _ _ _ _ _ q1466 q217 (Int.negSucc 1998) (Int.negSucc 1998) rfl
     have q1562 := Oom.fuse_left _ _ _ _ _ _ q1561 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1563 := Oom.fuse_right _ _ _ _ _ _ q1562 (Oom.L τ) (Int.negSucc 99) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
     have q1564 := Oom.fuse_left _ _ _ _ _ _ q1563 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1565 := Oom.fuse_cancel _ _ _ _ _ _ q1564 q1541 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1566 := Oom.fuse_both _ _ _ _ _ _ q1565 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q1569 := fun (q1540 : Oom.Miss false q1542 → False) (q1543 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q476 → Oom.Miss false q1545 → Oom.Miss true q1386 → Oom.Miss true (Oom.dot
       (Int.ofNat 2) Oom.dotU q1546) → False) (q1547 : Oom.Miss false q1515) (q1548 : Oom.Miss true q386) (q1549 : Oom.Miss true q1431) (q1550 : Oom.Miss true q476) (q1551 : Oom.Miss false q1351) (q1552 : Oom.Miss true q1386)
       (q1553 : Oom.Miss true q1389) => have q1555 := (fun (q1554 : Oom.Miss false q1542) => q1540 q1554 :); have q1568 := (fun (q1556 : Oom.Holds false q1542) => have q1560 := (Oom.fuse_pos _ _ _ _ _ _ q1559 (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1551 q1556 :); have q1567 := (Oom.fuse_pos _ _ _ _ _ _ q1566 rfl rfl rfl true _ q1553 q1556 :); (q1543 q1547 q1548 q1549 q1550 q1560 q1552 q1567 :) :); (Oom.pivot _ _ q1555 q1568 :)
     have q1570 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (τ ^ shield 100 :)) _ (shield_eq 100) (@Eq.refl Bool true)
     let q1573 := Oom.dot (Int.ofNat 1) (Oom.L 1) q1385
     let q1574 := Oom.dot (Int.ofNat 1) Oom.dotU q1573
     let q1575 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q1546)
     have q1586 := Oom.fuse_left _ _ _ _ _ _ q1466 q217 (Int.negSucc 1999) (Int.negSucc 1999) rfl
     have q1587 := Oom.fuse_left _ _ _ _ _ _ q1586 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1588 := Oom.fuse_left _ _ _ _ _ _ q1587 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q1588 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1592 := Oom.fuse_left _ _ _ _ _ _ q1562 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1593 := Oom.fuse_left _ _ _ _ _ _ q1592 q1541 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1594 := Oom.fuse_cancel _ _ _ _ _ _ q1593 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1595 := Oom.fuse_both _ _ _ _ _ _ q1594 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q1598 := fun (q1571 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
       (q1572 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q476 → Oom.Miss false q1545 → Oom.Miss true q1574 → Oom.Miss true q1575 → False) (q1576 : Oom.Miss false q1515) (q1577 : Oom.Miss true q386)
       (q1578 : Oom.Miss true q1431) (q1579 : Oom.Miss true q476) (q1580 : Oom.Miss false q1545) (q1581 : Oom.Miss true q1386) (q1582 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q1546)) => have q1584 := (fun (q1583 : Oom.Miss false
       (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q1571 q1583 :); have q1597 := (fun (q1585 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) =>
       have q1591 := (Oom.fuse_pos _ _ _ _ _ _ q1590 rfl rfl rfl true _ q1581 q1585 :); have q1596 := (Oom.fuse_pos _ _ _ _ _ _ q1595 rfl rfl rfl true _ q1582 q1585 :); (q1572 q1576 q1577 q1578 q1579 q1580 q1591 q1596 :) :);
       (Oom.pivot _ _ q1584 q1597 :)
     have q1599 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
     have q1614 := fun (q1600 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q1601 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) q424)) → Oom.Miss false q1545 → Oom.Miss true q1574 → Oom.Miss true q1575 → False) (q1602 : Oom.Miss false q1515) (q1603 : Oom.Miss true q386) (q1604 : Oom.Miss true q1431)
       (q1605 : Oom.Miss true q476) (q1606 : Oom.Miss false q1545) (q1607 : Oom.Miss true q1574) (q1608 : Oom.Miss true q1575) => have q1610 := (fun (q1609 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
       (Oom.L 1) Oom.dotZ))) => q1600 q1609 :); have q1613 := (fun (q1611 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q1601 q1602 q1603 q1604 (@Oom.fuse_pos _ _ _ _ _ q476
       (@Oom.fuse_both _ _ _ _ _ q424 (@Oom.fuse_cancel _ _ _ q424 _ q424 q1531 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) _ _ q1605 q1611) q1606 q1607 q1608 :); (Oom.pivot _ _ q1610 q1613 :)
     have q1615 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
     let q1617 := Oom.L f.progress
     let q1618 := Oom.dot (Int.ofNat 1) q1617 q1573
     let q1619 := Oom.dot (Int.ofNat 2) Oom.dotU q1618
     let q1620 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1617 (Oom.dot (Int.ofNat 1) q442 q1384))
     let q1622 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1617 Oom.dotZ)
     have q1631 := Oom.fuse_cancel _ _ _ _ _ _ q47 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q1632 := Oom.fuse_cancel _ _ _ _ _ _ q1631 q141 (Int.ofNat 400) (Int.ofNat 400) rfl
     have q1633 := Oom.fuse_cancel _ _ _ _ _ _ q1632 q217 (Int.negSucc 1999) (Int.negSucc 1999) rfl
     have q1634 := Oom.fuse_right _ _ _ _ _ _ q1633 q383 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1635 := Oom.fuse_cancel _ _ _ _ _ _ q1634 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1636 := Oom.fuse_right _ _ _ _ _ _ q1635 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1637 := Oom.fuse_cancel _ _ _ _ _ _ q1636 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1638 := Oom.fuse_both _ _ _ _ _ _ q1637 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
     have q1642 := Oom.fuse_right _ _ _ _ _ _ q53 q59 (Int.ofNat 4006) (Int.ofNat 4006) rfl
     have q1643 := Oom.fuse_right _ _ _ _ _ _ q1642 q141 (Int.ofNat 400) (Int.ofNat 400) rfl
     have q1644 := Oom.fuse_right _ _ _ _ _ _ q1643 q217 (Int.negSucc 1999) (Int.negSucc 1999) rfl
     have q1645 := Oom.fuse_right _ _ _ _ _ _ q1644 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1646 := Oom.fuse_right _ _ _ _ _ _ q1645 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1647 := Oom.fuse_right _ _ _ _ _ _ q1646 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1648 := Oom.fuse_cancel _ _ _ _ _ _ q1647 q1617 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1649 := Oom.fuse_both _ _ _ _ _ _ q1648 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
     have q1651 := Oom.fuse_both _ _ _ _ _ _ q1643 q217 (Int.ofNat 1) (Int.negSucc 1999) (Int.negSucc 1998) rfl
     have q1652 := Oom.fuse_right _ _ _ _ _ _ q1651 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1653 := Oom.fuse_right _ _ _ _ _ _ q1652 q442 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1654 := Oom.fuse_left _ _ _ _ _ _ q1653 q1541 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1655 := Oom.fuse_right _ _ _ _ _ _ q1654 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1656 := Oom.fuse_cancel _ _ _ _ _ _ q1655 q1617 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1657 := Oom.fuse_both _ _ _ _ _ _ q1656 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
     have q1660 := fun (q1616 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q1619 → Oom.Miss true q1620 → False) (q1621 : Oom.Miss false q1545 → Oom.Miss false q1622 → Oom.Miss false (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1617 (Oom.dot (Int.negSucc 0) q1541 q1449))) → False) (q1623 : Oom.Miss false q1515) (q1624 : Oom.Miss true q386) (q1625 : Oom.Miss true q1431) (q1626 : Oom.Miss true (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) q424))) (q1627 : Oom.Miss false q1545) (q1628 : Oom.Miss true q1574) (q1629 : Oom.Miss true q1575) => have q1640 := (fun (q1630 : Oom.Miss true q1619) =>
       have q1639 := (Oom.fuse_neg _ _ _ _ _ _ q1638 rfl rfl rfl true _ q1626 q1630 :); (q1616 q1623 q1624 q1625 q1630 q1639 :) :); have q1659 := (fun (q1641 : Oom.Holds true q1619) =>
       have q1650 := (Oom.fuse_pos _ _ _ _ _ _ q1649 rfl rfl rfl false _ q1628 q1641 :); have q1658 := (Oom.fuse_pos _ _ _ _ _ _ q1657 rfl rfl rfl false _ q1629 q1641 :); (q1621 q1627 q1650 q1658 :) :); (Oom.pivot _ _ q1640 q1659 :)
     let q1663 := Oom.dot (Int.ofNat 1) Oom.dotU q518
     have q1671 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1675 := fun (q1661 : Oom.Miss false q516 → False) (q1662 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1663 → Oom.Miss true q1619 → Oom.Miss true q1620 → False) (q1664 : Oom.Miss false q1515)
       (q1665 : Oom.Miss true q386) (q1666 : Oom.Miss true q1431) (q1667 : Oom.Miss true q1619) (q1668 : Oom.Miss true q1620) => have q1673 := (fun (q1670 : Oom.Holds false q516) => have q1672 := (Oom.fuse_pos _ _ _ _ _ _ q1671
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1666 q1670 :); (q1662 q1664 q1665 q1672 q1667 q1668 :) :); (Oom.pivot _ _ (fun (q1669 : Oom.Miss false q516) => q1661 q1669) q1673 :)
     let q1678 := Oom.dot (Int.ofNat 1) Oom.dotU q539
     have q1686 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1690 := fun (q1676 : Oom.Miss false q537 → False) (q1677 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1678 → Oom.Miss true q1619 → Oom.Miss true q1620 → False) (q1679 : Oom.Miss false q1515)
       (q1680 : Oom.Miss true q386) (q1681 : Oom.Miss true q1663) (q1682 : Oom.Miss true q1619) (q1683 : Oom.Miss true q1620) => have q1688 := (fun (q1685 : Oom.Holds false q537) => have q1687 := (Oom.fuse_pos _ _ _ _ _ _ q1686
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1681 q1685 :); (q1677 q1679 q1680 q1687 q1682 q1683 :) :); (Oom.pivot _ _ (fun (q1684 : Oom.Miss false q537) => q1676 q1684) q1688 :)
     let q1693 := Oom.dot (Int.ofNat 1) Oom.dotU q558
     have q1701 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1705 := fun (q1691 : Oom.Miss false q556 → False) (q1692 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1693 → Oom.Miss true q1619 → Oom.Miss true q1620 → False) (q1694 : Oom.Miss false q1515)
       (q1695 : Oom.Miss true q386) (q1696 : Oom.Miss true q1678) (q1697 : Oom.Miss true q1619) (q1698 : Oom.Miss true q1620) => have q1703 := (fun (q1700 : Oom.Holds false q556) => have q1702 := (Oom.fuse_pos _ _ _ _ _ _ q1701
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1696 q1700 :); (q1692 q1694 q1695 q1702 q1697 q1698 :) :); (Oom.pivot _ _ (fun (q1699 : Oom.Miss false q556) => q1691 q1699) q1703 :)
     let q1708 := Oom.dot (Int.ofNat 1) Oom.dotU q577
     let q1709 := Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.ofNat 1) q312 (Oom.dot (Int.negSucc 1999) q217 (Oom.dot (Int.ofNat 396) q141 (Oom.dot (Int.ofNat 6) q59 Oom.dotZ))))
     let q1710 := Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.ofNat 1) q383 q1709)
     let q1711 := Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.ofNat 1) q1617 (Oom.dot (Int.ofNat 1) (Oom.L 1) q1710)))
     let q1712 := Oom.dot (Int.ofNat 2) Oom.dotU q1711
     let q1713 := Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.ofNat 1) q1617 (Oom.dot (Int.ofNat 1) q442 q1709)))
     let q1714 := Oom.dot (Int.ofNat 1) Oom.dotU q1713
     have q1722 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1724 := Oom.fuse_both _ _ _ _ _ _ q582 q141 (Int.ofNat 396) (Int.ofNat 4) (Int.ofNat 400) rfl
     have q1725 := Oom.fuse_left _ _ _ _ _ _ q1724 q217 (Int.negSucc 1999) (Int.negSucc 1999) rfl
     have q1726 := Oom.fuse_cancel _ _ _ _ _ _ q1725 q312 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1727 := Oom.fuse_cancel _ _ _ _ _ _ q1726 q347 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1728 := Oom.fuse_left _ _ _ _ _ _ q1727 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1729 := Oom.fuse_left _ _ _ _ _ _ q1728 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1730 := Oom.fuse_left _ _ _ _ _ _ q1729 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1731 := Oom.fuse_left _ _ _ _ _ _ q1730 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1732 := Oom.fuse_cancel _ _ _ _ _ _ q1731 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1733 := Oom.fuse_cancel _ _ _ _ _ _ q1732 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1734 := Oom.fuse_both _ _ _ _ _ _ q1733 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q1736 := Oom.fuse_left _ _ _ _ _ _ q1727 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1737 := Oom.fuse_left _ _ _ _ _ _ q1736 q1617 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1738 := Oom.fuse_cancel _ _ _ _ _ _ q1737 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1739 := Oom.fuse_cancel _ _ _ _ _ _ q1738 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1740 := Oom.fuse_both _ _ _ _ _ _ q1739 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q1744 := fun (q1706 : Oom.Miss false q575 → False) (q1707 : Oom.Miss false q1515 → Oom.Miss true q386 → Oom.Miss true q1708 → Oom.Miss true q1712 → Oom.Miss true q1714 → False) (q1715 : Oom.Miss false q1515)
       (q1716 : Oom.Miss true q386) (q1717 : Oom.Miss true q1693) (q1718 : Oom.Miss true q1619) (q1719 : Oom.Miss true q1620) => have q1742 := (fun (q1721 : Oom.Holds false q575) => have q1723 := (Oom.fuse_pos _ _ _ _ _ _ q1722
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1717 q1721 :); have q1735 := (Oom.fuse_pos _ _ _ _ _ _ q1734 rfl rfl rfl true _ q1718 q1721 :);
       have q1741 := (Oom.fuse_pos _ _ _ _ _ _ q1740 rfl rfl rfl true _ q1719 q1721 :); (q1707 q1715 q1716 q1723 q1735 q1741 :) :); (Oom.pivot _ _ (fun (q1720 : Oom.Miss false q575) => q1706 q1720) q1742 :)
     let q1746 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1170 (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 8) q59 Oom.dotZ))))
     let q1748 := Oom.dot (Int.ofNat 2) Oom.dotU q1173
     have q1757 := Oom.fuse_both _ _ _ _ _ _ q53 q59 (Int.ofNat 6) (Int.negSucc 8) (Int.negSucc 2) rfl
     have q1758 := Oom.fuse_right _ _ _ _ _ _ q1757 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1759 := Oom.fuse_cancel _ _ _ _ _ _ q1758 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1760 := Oom.fuse_cancel _ _ _ _ _ _ q1759 q1170 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1761 := Oom.fuse_both _ _ _ _ _ _ q1760 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) rfl
     have q1764 := fun (q1745 : Oom.Miss false q1746 → False) (q1747 : Oom.Miss false q1515 → Oom.Miss true q1748 → Oom.Miss true q1708 → Oom.Miss true q1712 → Oom.Miss true q1714 → False) (q1749 : Oom.Miss false q1515)
       (q1750 : Oom.Miss true q386) (q1751 : Oom.Miss true q1708) (q1752 : Oom.Miss true q1712) (q1753 : Oom.Miss true q1714) => have q1755 := (fun (q1754 : Oom.Miss false q1746) => q1745 q1754 :); have q1763 := (fun
       (q1756 : Oom.Holds false q1746) => have q1762 := (Oom.fuse_pos _ _ _ _ _ _ q1761 rfl rfl rfl true _ q1750 q1756 :); (q1747 q1749 q1762 q1751 q1752 q1753 :) :); (Oom.pivot _ _ q1755 q1763 :)
     let q1766 := Oom.L (2 * budget c x)
     have q1769 := fun (q1765 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1170 (Oom.dot (Int.ofNat 1) q1766 q473)))) (q1767 : Oom.Miss false q1171) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1170 _ _ _ (@Oom.Order.step _ _ q383 q1766 _ q473 rfl) rfl) q1765) q1767
     have q1770 := Oom.fuse_right _ _ _ _ _ _ q47 q59 (Int.negSucc 8) (Int.ofNat 9) rfl
     have q1771 := Oom.fuse_cancel _ _ _ _ _ _ q1770 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1772 := Oom.fuse_right _ _ _ _ _ _ q1771 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1773 := Oom.fuse_left _ _ _ _ _ _ q1772 q1766 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1774 := Oom.fuse_cancel _ _ _ _ _ _ q1773 q1170 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1775 := Oom.fuse_both _ _ _ _ _ _ q1774 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1776 := Oom.fuse_cancel _ _ _ _ _ _ q53 q59 (Int.ofNat 9) (Int.negSucc 8) rfl
     have q1777 := Oom.fuse_cancel _ _ _ _ _ _ q1776 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q1766 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q1781 := Oom.L (budget c x)
     have q1783 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * budget c x))
     have q1785 := fun (q1780 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1766 (Oom.dot (Int.ofNat 1) q1781 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q1782 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1766 Oom.dotZ))) => And.left q1783 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1766 _ _ _ (@Oom.Order.step _ _ _ q1781 _ _ rfl) rfl) q1780) q1782
     have q1786 := Oom.fuse_right _ _ _ _ _ _ q1770 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1787 := Oom.fuse_left _ _ _ _ _ _ q1786 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1788 := Oom.fuse_left _ _ _ _ _ _ q1787 q1781 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1789 := Oom.fuse_cancel _ _ _ _ _ _ q1788 q1766 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1790 := Oom.fuse_both _ _ _ _ _ _ q1789 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1791 := Oom.eq_le (budget c x) _ (@Eq.refl ℕ (x / c.r ^ 9 :))
     let q1793 := Oom.L (x / c.r ^ 9)
     let q1794 := Oom.L (c.r ^ 9)
     have q1796 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (x / c.r ^ 9 :))
     have q1798 := fun (q1792 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1793 (Oom.dot (Int.negSucc 0) q1794 (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))))) (q1795 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1793 Oom.dotZ))) => And.left q1796 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1793 _ _ _ (@Oom.Order.step _ _ _ q1794 _ _ rfl) rfl) q1792) q1795
     have q1799 := Oom.fuse_cancel _ _ _ _ _ _ q1770 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1800 := Oom.fuse_left _ _ _ _ _ _ q1799 q1794 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1801 := Oom.fuse_cancel _ _ _ _ _ _ q1800 q1793 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1802 := Oom.fuse_both _ _ _ _ _ _ q1801 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1803 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
     have q1804 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
     have q1805 := Oom.fuse_right _ _ _ _ _ _ q1804 q59 (Int.negSucc 8) (Int.ofNat 1) rfl
     have q1806 := Oom.fuse_left _ _ _ _ _ _ q1805 q1089 (Int.negSucc 8) (Int.negSucc 0) rfl
     have q1807 := Oom.fuse_cancel _ _ _ _ _ _ q1806 q1794 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1808 := Oom.fuse_both _ _ _ _ _ _ q1807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1809 := Oom.fuse_neg _ _ _ _ _ _ q1808 rfl rfl rfl false false q1148
     have q1810 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1794 (Oom.dot (Int.negSucc 8) q1089 Oom.dotZ)))) _ q1803 q1809
     have q1811 := Oom.fuse_cancel _ _ _ _ _ _ q1776 q1794 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1812 := Oom.fuse_both _ _ _ _ _ _ q1811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q1813 := Oom.fuse_pos _ _ _ _ _ _ q1812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1810)
     have q1814 := Oom.fuse_neg _ _ _ _ _ _ q1802 rfl rfl rfl false false q1813
     have q1815 := Oom.fuse_both _ _ _ _ _ _ q53 q59 (Int.ofNat 9) (Int.ofNat 4000) (Int.ofNat 4009) rfl
     have q1816 := Oom.fuse_right _ _ _ _ _ _ q1815 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q1817 := Oom.fuse_right _ _ _ _ _ _ q1816 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1818 := Oom.fuse_right _ _ _ _ _ _ q1817 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1819 := Oom.fuse_right _ _ _ _ _ _ q1818 q555 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1820 := Oom.fuse_cancel _ _ _ _ _ _ q1819 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1821 := Oom.fuse_both _ _ _ _ _ _ q1820 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q1822 := Oom.fuse_both _ _ _ _ _ _ q53 q59 (Int.ofNat 4009) (Int.negSucc 3999999999999999999) (Int.negSucc 3999999999999995990) rfl
     have q1823 := Oom.fuse_left _ _ _ _ _ _ q1822 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q1824 := Oom.fuse_left _ _ _ _ _ _ q1823 q312 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1825 := Oom.fuse_left _ _ _ _ _ _ q1824 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q1825 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1827 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
     have q1828 := Oom.fuse_left _ _ _ _ _ _ q53 q59 (Int.negSucc 3999999999999995990) (Int.negSucc 3999999999999995990) rfl
     have q1829 := Oom.fuse_left _ _ _ _ _ _ q1828 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q1830 := Oom.fuse_both _ _ _ _ _ _ q1829 q312 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
     have q1831 := Oom.fuse_cancel _ _ _ _ _ _ q1830 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1832 := Oom.fuse_both _ _ _ _ _ _ q1831 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
     have q1833 := Oom.fuse_left _ _ _ _ _ _ q322 q59 (Int.negSucc 3999999999999995990) (Int.negSucc 3999999999999995990) rfl
     have q1834 := Oom.fuse_left _ _ _ _ _ _ q1833 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q1835 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999)
     have q1836 := Oom.fuse_right _ _ _ _ _ _ q1834 q277 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) q1835
     have q1837 := Oom.fuse_cancel _ _ _ _ _ _ q1836 q312 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1838 := Oom.fuse_both _ _ _ _ _ _ q1837 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
     have q1839 := Oom.fuse_left _ _ _ _ _ _ q288 q59 (Int.negSucc 3999999999999995990) (Int.negSucc 3999999999999995990) rfl
     have q1840 := Oom.fuse_left _ _ _ _ _ _ q1839 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q1841 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999999)
     have q1842 := Oom.fuse_right _ _ _ _ _ _ q1840 q217 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999999999) q1841
     have q1843 := Oom.fuse_cancel _ _ _ _ _ _ q1842 q277 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1844 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
     have q1845 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000000000) (Int.ofNat 1)
     have q1846 := Oom.fuse_left _ _ _ _ _ _ q1845 q59 (Int.negSucc 3999999999999995990) (Int.negSucc 3999999999999995990) (@Eq.refl ℤ (Int.negSucc 3999999999999995990))
     have q1847 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995)
     have q1848 := Oom.fuse_both _ _ _ _ _ _ q1846 q141 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) q1847
     have q1849 := Oom.fuse_cancel _ _ _ _ _ _ q1848 q217 (Int.negSucc 1000000000000000000999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1850 := Oom.fuse_both _ _ _ _ _ _ q1849 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
     have q1851 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999999999999999999999999996) (Int.ofNat 1)
     have q1852 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995990)
     have q1853 := Oom.fuse_both _ _ _ _ _ _ q1851 q59 (Int.negSucc 3999999999999995990) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995990) q1852
     have q1854 := Oom.fuse_cancel _ _ _ _ _ _ q1853 q141 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1855 := Oom.fuse_both _ _ _ _ _ _ q1854 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q1856 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995991) (Int.ofNat 20)
     have q1857 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995990999999999999999999999999999999999999)
     have q1858 := Oom.fuse_right _ _ _ _ _ _ q1856 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999799549999999999999999999999999999999999) q1857
     have q1859 := Oom.fuse_cancel _ _ _ _ _ _ q1858 q59 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995990) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1860 := Oom.fuse_both _ _ _ _ _ _ q1859 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
     have q1861 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999799550000000000000000000000000000000000)
       (Int.ofNat 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999799550000000000000000000000000000000000000000000000000003)
     have q1862 := Oom.fuse_cancel _ _ _ _ _ _ q1861 q10 (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999799549999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q1863 := @Eq.refl ℤ (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999799550000000000000000000000000000000000000000000000000002)
     have q1864 := Oom.fuse_both _ _ _ _ _ _ q1862 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1863
     have q1865 := Oom.fuse_pos _ _ _ _ _ _ q1864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q1866 := Oom.fuse_pos _ _ _ _ _ _ q1860 rfl rfl rfl true _ q1865 q772
     have q1867 := Oom.fuse_pos _ _ _ _ _ _ q1855 rfl rfl rfl true _ q1866 q774
     have q1868 := Oom.fuse_pos _ _ _ _ _ _ q1850 rfl rfl rfl true _ q1867 q776
     have q1869 := Oom.fuse_pos _ _ _ _ _ _ q1844 rfl rfl rfl true _ q1868 q778
     have q1870 := Oom.fuse_pos _ _ _ _ _ _ q1838 rfl rfl rfl true _ q1869 q780
     have q1871 := Oom.fuse_pos _ _ _ _ _ _ q1832 rfl rfl rfl true _ q1870 q782
     have q1872 := Oom.fuse_pos _ _ _ _ _ _ q1827 rfl rfl rfl true _ q1871 q899
     have q1873 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q595 q1168)
     have q1874 := Oom.fuse_pos _ _ _ _ _ _ q1821 rfl rfl rfl true _ q1872 q1873
     have q1875 := Oom.fuse_cancel _ _ _ _ _ _ q1786 q1793 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1876 := Oom.fuse_both _ _ _ _ _ _ q1875 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1877 := Oom.fuse_neg _ _ _ _ _ _ q1876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1874
     have q1878 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1798 q1814 q1877)
     have q1879 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q1793 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1880 := Oom.fuse_both _ _ _ _ _ _ q1879 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1881 := Oom.fuse_pos _ _ _ _ _ _ q1880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1878
     have q1882 := Oom.fuse_left _ _ _ _ _ _ q1786 q1793 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1883 := Oom.fuse_cancel _ _ _ _ _ _ q1882 q1781 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1884 := Oom.fuse_both _ _ _ _ _ _ q1883 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1885 := Oom.fuse_neg _ _ _ _ _ _ q1884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1881
     have q1886 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1781 (Oom.dot (Int.ofNat 1) q1793 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1791) q1885
     have q1887 := Oom.fuse_left _ _ _ _ _ _ q1777 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1888 := Oom.fuse_cancel _ _ _ _ _ _ q1887 q1781 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1889 := Oom.fuse_both _ _ _ _ _ _ q1888 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1890 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1891 := Oom.fuse_both _ _ _ _ _ _ q1890 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q1892 := Oom.fuse_pos _ _ _ _ _ _ q1891 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
     have q1893 := Oom.fuse_pos _ _ _ _ _ _ q1889 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1892 (Oom.FM.Forward.toHolds _ _ q1886)
     have q1894 := Oom.fuse_neg _ _ _ _ _ _ q1790 rfl rfl rfl false false q1893
     have q1895 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995991) (Int.ofNat 1)
     have q1896 := Oom.fuse_right _ _ _ _ _ _ q1895 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995990999999999999999999999999999999999999) q1857
     have q1897 := Oom.fuse_cancel _ _ _ _ _ _ q1896 q59 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995990) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1898 := Oom.fuse_both _ _ _ _ _ _ q1897 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) (@Eq.refl ℤ (Int.negSucc 60))
     have q1899 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995991000000000000000000000000000000000000)
       (Int.ofNat 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995991000000000000000000000000000000000000000000000000000061)
     have q1900 := Oom.fuse_cancel _ _ _ _ _ _ q1899 q10 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995990999999999999999999999999999999999999) (Int.ofNat 1)
       (@Eq.refl ℤ (Int.ofNat 0))
     have q1901 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000003999999999999995991000000000000000000000000000000000000000000000000000060)
     have q1902 := Oom.fuse_both _ _ _ _ _ _ q1900 Oom.dotU (Int.negSucc 60) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1901
     have q1903 := Oom.fuse_pos _ _ _ _ _ _ q1902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q1904 := Oom.fuse_pos _ _ _ _ _ _ q1898 rfl rfl rfl true _ q1903 q772
     have q1905 := Oom.fuse_both _ _ _ _ _ _ q1854 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
     have q1906 := Oom.fuse_pos _ _ _ _ _ _ q1905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1904 q774
     have q1907 := Oom.fuse_both _ _ _ _ _ _ q1849 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
     have q1908 := Oom.fuse_pos _ _ _ _ _ _ q1907 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1906 q776
     have q1909 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
     have q1910 := Oom.fuse_pos _ _ _ _ _ _ q1909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1908 q778
     have q1911 := Oom.fuse_both _ _ _ _ _ _ q1837 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
     have q1912 := Oom.fuse_pos _ _ _ _ _ _ q1911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1910 q780
     have q1913 := Oom.fuse_both _ _ _ _ _ _ q1831 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
     have q1914 := Oom.fuse_pos _ _ _ _ _ _ q1913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1912 q782
     have q1915 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 60) rfl
     have q1916 := Oom.fuse_pos _ _ _ _ _ _ q1915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1914 q899
     have q1917 := Oom.fuse_both _ _ _ _ _ _ q1820 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
     have q1918 := Oom.fuse_pos _ _ _ _ _ _ q1917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1916 q1873
     have q1919 := Oom.fuse_cancel _ _ _ _ _ _ q1786 q1766 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1920 := Oom.fuse_both _ _ _ _ _ _ q1919 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1921 := Oom.fuse_neg _ _ _ _ _ _ q1920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1918
     have q1922 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1785 q1894 q1921)
     have q1923 := Oom.fuse_pos _ _ _ _ _ _ q1779 rfl rfl rfl true _ Oom.miss_zero q1922
     have q1924 := Oom.fuse_neg _ _ _ _ _ _ q1775 rfl rfl rfl false false q1923
     have q1925 := Oom.fuse_right _ _ _ _ _ _ q1770 q383 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1926 := Oom.fuse_right _ _ _ _ _ _ q1925 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1927 := Oom.fuse_cancel _ _ _ _ _ _ q1926 q1170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q1928 := Oom.fuse_both _ _ _ _ _ _ q1927 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1929 := Oom.fuse_left _ _ _ _ _ _ q1818 q383 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1930 := Oom.fuse_right _ _ _ _ _ _ q1929 q555 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q1930 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1932 := Oom.fuse_both _ _ _ _ _ _ q1931 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q1933 := Oom.fuse_left _ _ _ _ _ _ q1829 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1934 := Oom.fuse_left _ _ _ _ _ _ q1933 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q1935 := Oom.fuse_cancel _ _ _ _ _ _ q1934 q383 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1936 := Oom.fuse_both _ _ _ _ _ _ q1935 Oom.dotU (Int.negSucc 60) (Int.ofNat 1) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q1937 := Oom.fuse_pos _ _ _ _ _ _ q1936 rfl rfl rfl true _ q1871 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q4))
     have q1938 := Oom.fuse_left _ _ _ _ _ _ q1825 q383 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1939 := Oom.fuse_cancel _ _ _ _ _ _ q1938 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q1940 := Oom.fuse_both _ _ _ _ _ _ q1939 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 60) (@Eq.refl ℤ (Int.negSucc 60))
     have q1941 := Oom.fuse_pos _ _ _ _ _ _ q1940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1937 q899
     have q1942 := Oom.fuse_pos _ _ _ _ _ _ q1932 rfl rfl rfl true _ q1941 q1873
     have q1943 := Oom.fuse_neg _ _ _ _ _ _ q1928 rfl rfl rfl false false q1942
     let q1945 := Oom.L (tax + 1)
     let q1946 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1945 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
     let q1948 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1945 (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.ofNat 1) q1617 q1710))))
     have q1957 := Oom.fuse_left _ _ _ _ _ _ q1180 q141 (Int.ofNat 396) (Int.ofNat 396) rfl
     have q1958 := Oom.fuse_left _ _ _ _ _ _ q1957 q217 (Int.negSucc 1999) (Int.negSucc 1999) rfl
     have q1959 := Oom.fuse_left _ _ _ _ _ _ q1958 q312 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1960 := Oom.fuse_left _ _ _ _ _ _ q1959 q347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1961 := Oom.fuse_left _ _ _ _ _ _ q1960 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1962 := Oom.fuse_left _ _ _ _ _ _ q1961 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1963 := Oom.fuse_right _ _ _ _ _ _ q1962 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1964 := Oom.fuse_left _ _ _ _ _ _ q1963 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1965 := Oom.fuse_left _ _ _ _ _ _ q1964 q555 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1966 := Oom.fuse_left _ _ _ _ _ _ q1965 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1967 := Oom.fuse_cancel _ _ _ _ _ _ q1966 q1945 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q1968 := Oom.fuse_both _ _ _ _ _ _ q1967 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q1971 := fun (q1944 : Oom.Miss false q1946 → Oom.Miss false q1515 → False) (q1947 : Oom.Miss true q1748 → Oom.Miss true q1708 → Oom.Miss true q1948 → Oom.Miss true q1714 → False) (q1949 : Oom.Miss false q1515)
       (q1950 : Oom.Miss true q1748) (q1951 : Oom.Miss true q1708) (q1952 : Oom.Miss true q1712) (q1953 : Oom.Miss true q1714) => have q1955 := (fun (q1954 : Oom.Miss false q1946) => q1944 q1954 q1949 :); have q1970 := (fun
       (q1956 : Oom.Holds false q1946) => have q1969 := (Oom.fuse_pos _ _ _ _ _ _ q1968 rfl rfl rfl true _ q1952 q1956 :); (q1947 q1950 q1951 q1969 q1953 :) :); (Oom.pivot _ _ q1955 q1970 :)
     have q1972 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (tax + 1)))
     let q1974 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1189 q1713)
     have q1983 := Oom.fuse_right _ _ _ _ _ _ q53 q59 (Int.ofNat 6) (Int.ofNat 6) rfl
     have q1984 := Oom.fuse_right _ _ _ _ _ _ q1983 q141 (Int.ofNat 396) (Int.ofNat 396) rfl
     have q1985 := Oom.fuse_right _ _ _ _ _ _ q1984 q217 (Int.negSucc 1999) (Int.negSucc 1999) rfl
     have q1986 := Oom.fuse_right _ _ _ _ _ _ q1985 q312 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q1987 := Oom.fuse_right _ _ _ _ _ _ q1986 q347 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1988 := Oom.fuse_left _ _ _ _ _ _ q1987 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1989 := Oom.fuse_right _ _ _ _ _ _ q1988 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1990 := Oom.fuse_right _ _ _ _ _ _ q1989 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1991 := Oom.fuse_right _ _ _ _ _ _ q1990 q555 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1992 := Oom.fuse_right _ _ _ _ _ _ q1991 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q1993 := Oom.fuse_left _ _ _ _ _ _ q1992 q1945 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1994 := Oom.fuse_cancel _ _ _ _ _ _ q1993 q1189 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q1995 := Oom.fuse_both _ _ _ _ _ _ q1994 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
     have q1997 := Oom.fuse_right _ _ _ _ _ _ q1987 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1998 := Oom.fuse_right _ _ _ _ _ _ q1997 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q1999 := Oom.fuse_right _ _ _ _ _ _ q1998 q555 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2000 := Oom.fuse_right _ _ _ _ _ _ q1999 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2001 := Oom.fuse_cancel _ _ _ _ _ _ q2000 q1189 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2002 := Oom.fuse_both _ _ _ _ _ _ q2001 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
     have q2005 := fun (q1973 : Oom.Miss true q1748 → Oom.Miss true q1974 → Oom.Miss true q1708 → False) (q1975 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1189 (Oom.dot
       (Int.ofNat 1) q1945 q473))) → Oom.Miss false q1190 → False) (q1976 : Oom.Miss true q1748) (q1977 : Oom.Miss true q1708) (q1978 : Oom.Miss true q1948) (q1979 : Oom.Miss true q1714) => have q1981 := (fun
       (q1980 : Oom.Miss true q1974) => q1973 q1976 q1980 q1977 :); have q2004 := (fun (q1982 : Oom.Holds true q1974) => have q1996 := (Oom.fuse_pos _ _ _ _ _ _ q1995 rfl rfl rfl false _ q1978 q1982 :);
       have q2003 := (Oom.fuse_pos _ _ _ _ _ _ q2002 rfl rfl rfl false _ q1979 q1982 :); (q1975 q1996 q2003 :) :); (Oom.pivot _ _ q1981 q2004 :)
     let q2007 := Oom.L q6
     let q2008 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2007 (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.ofNat 1) q1617 (Oom.dot (Int.ofNat 1) q442 (Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.ofNat 1) q312 (Oom.dot
       (Int.negSucc 1999) q217 (Oom.dot (Int.ofNat 396) q141 Oom.dotZ))))))))
     have q2016 := Oom.fuse_right _ _ _ _ _ _ q1180 q141 (Int.ofNat 396) (Int.ofNat 396) rfl
     have q2017 := Oom.fuse_right _ _ _ _ _ _ q2016 q217 (Int.negSucc 1999) (Int.negSucc 1999) rfl
     have q2018 := Oom.fuse_right _ _ _ _ _ _ q2017 q312 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2019 := Oom.fuse_right _ _ _ _ _ _ q2018 q347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2020 := Oom.fuse_right _ _ _ _ _ _ q2019 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2021 := Oom.fuse_right _ _ _ _ _ _ q2020 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2022 := Oom.fuse_right _ _ _ _ _ _ q2021 q555 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2023 := Oom.fuse_left _ _ _ _ _ _ q2022 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2024 := Oom.fuse_left _ _ _ _ _ _ q2023 q1189 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2025 := Oom.fuse_cancel _ _ _ _ _ _ q2024 q2007 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2026 := Oom.fuse_both _ _ _ _ _ _ q2025 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
     have q2029 := fun (q2006 : Oom.Miss false q2008 → False) (q2009 : Oom.Miss true q1748 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2007 (Oom.dot (Int.ofNat 1) q1189 q577))) → Oom.Miss true q1708 → False)
       (q2010 : Oom.Miss true q1748) (q2011 : Oom.Miss true q1974) (q2012 : Oom.Miss true q1708) => have q2014 := (fun (q2013 : Oom.Miss false q2008) => q2006 q2013 :); have q2028 := (fun (q2015 : Oom.Holds false q2008) =>
       have q2027 := (Oom.fuse_pos _ _ _ _ _ _ q2026 rfl rfl rfl true _ q2011 q2015 :); (q2009 q2010 q2027 q2012 :) :); (Oom.pivot _ _ q2014 q2028 :)
     have q2030 := Oom.fuse_right _ _ _ _ _ _ q47 q141 (Int.ofNat 396) (Int.negSucc 395) rfl
     have q2031 := Oom.fuse_right _ _ _ _ _ _ q2030 q217 (Int.negSucc 1999) (Int.ofNat 2000) rfl
     have q2032 := Oom.fuse_right _ _ _ _ _ _ q2031 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2033 := Oom.fuse_right _ _ _ _ _ _ q2032 q347 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2034 := Oom.fuse_right _ _ _ _ _ _ q2033 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2035 := Oom.fuse_right _ _ _ _ _ _ q2034 q1617 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2036 := Oom.fuse_right _ _ _ _ _ _ q2035 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q2037 := Oom.L (Nat.card (f.B × (Vec t.h × Vec (Press.lo c)) × Vec t.k))
     have q2038 := Oom.fuse_left _ _ _ _ _ _ q2036 q2037 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2039 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q2007 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2040 := Oom.fuse_both _ _ _ _ _ _ q2039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2041 := Oom.fuse_cancel _ _ _ _ _ _ q53 q141 (Int.negSucc 395) (Int.ofNat 396) rfl
     have q2042 := Oom.fuse_cancel _ _ _ _ _ _ q2041 q217 (Int.ofNat 2000) (Int.negSucc 1999) rfl
     have q2043 := Oom.fuse_cancel _ _ _ _ _ _ q2042 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2044 := Oom.fuse_cancel _ _ _ _ _ _ q2043 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2045 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2046 := Oom.fuse_cancel _ _ _ _ _ _ q2045 q1617 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2047 := Oom.fuse_cancel _ _ _ _ _ _ q2046 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2048 := Oom.fuse_cancel _ _ _ _ _ _ q2047 q2037 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2049 := Oom.fuse_both _ _ _ _ _ _ q2048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q2051 := Nat.card ((Vec t.h × Vec (Press.lo c)) × Vec t.k)
     let q2052 := Oom.L (Nat.card f.B * q2051)
     let q2053 := Oom.L q2051
     let q2054 := Oom.L (Nat.card f.B)
     have q2057 := fun (q2050 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2052 (Oom.dot (Int.ofNat 1) q2053 (Oom.dot (Int.ofNat 1) q2054 Oom.dotZ))))) (q2055 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q2052 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q2051 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2052 _ _ _ (@Oom.Order.step _ _ q2054 q2053 _ _ rfl) rfl) q2050) q2055
     have q2058 := Oom.fuse_left _ _ _ _ _ _ q2036 q2054 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2059 := Oom.fuse_left _ _ _ _ _ _ q2058 q2053 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2060 := Oom.fuse_cancel _ _ _ _ _ _ q2059 q2052 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2061 := Oom.fuse_both _ _ _ _ _ _ q2060 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2062 := Oom.fuse_left _ _ _ _ _ _ q53 q141 (Int.negSucc 395) (Int.negSucc 395) rfl
     have q2063 := Oom.fuse_cancel _ _ _ _ _ _ q2062 q217 (Int.ofNat 2000) (Int.negSucc 1999) rfl
     have q2064 := Oom.fuse_right _ _ _ _ _ _ q2063 q277 (Int.ofNat 10) (Int.ofNat 10) rfl
     have q2065 := Oom.fuse_left _ _ _ _ _ _ q2064 q312 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2066 := Oom.fuse_left _ _ _ _ _ _ q2065 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2067 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2068 := Oom.fuse_left _ _ _ _ _ _ q2067 q1617 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2069 := Oom.fuse_left _ _ _ _ _ _ q2068 q555 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2070 := Oom.fuse_left _ _ _ _ _ _ q2069 q2054 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2071 := Oom.fuse_cancel _ _ _ _ _ _ q2070 q2053 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2072 := Oom.fuse_both _ _ _ _ _ _ q2071 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2073 := Oom.fuse_cancel _ _ _ _ _ _ q2041 q277 (Int.ofNat 10) (Int.negSucc 9) rfl
     have q2074 := Oom.fuse_cancel _ _ _ _ _ _ q2073 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2075 := Oom.fuse_cancel _ _ _ _ _ _ q2074 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2076 := Oom.fuse_cancel _ _ _ _ _ _ q2075 q1617 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2077 := Oom.fuse_cancel _ _ _ _ _ _ q2076 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2078 := Oom.fuse_cancel _ _ _ _ _ _ q2077 q2054 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2079 := Oom.fuse_both _ _ _ _ _ _ q2078 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2080 := Oom.fuse_right _ _ _ _ _ _ q2030 q277 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q2081 := Oom.fuse_right _ _ _ _ _ _ q2080 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2082 := Oom.fuse_right _ _ _ _ _ _ q2081 q347 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2083 := Oom.fuse_right _ _ _ _ _ _ q2082 q1617 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2084 := Oom.fuse_right _ _ _ _ _ _ q2083 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q2085 := Oom.L (f.progress * Scale.graphSize c)
     have q2086 := Oom.fuse_left _ _ _ _ _ _ q2084 q2085 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2087 := Oom.fuse_cancel _ _ _ _ _ _ q2086 q2054 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2088 := Oom.fuse_both _ _ _ _ _ _ q2087 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2091 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.progress * Scale.graphSize c))
     have q2093 := fun (q2089 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2085 (Oom.dot (Int.ofNat 1) (Oom.L (Scale.graphSize c)) (Oom.dot (Int.ofNat 1) q1617 Oom.dotZ))))) (q2090 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2085 Oom.dotZ))) => And.left q2091 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2085 _ _ _ (@Oom.Order.step _ _ q1617 _ _ _ rfl) rfl) q2089) q2090
     have q2094 := Oom.fuse_cancel _ _ _ _ _ _ q2082 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2095 := Oom.fuse_right _ _ _ _ _ _ q2094 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2096 := Oom.fuse_left _ _ _ _ _ _ q2095 (Oom.L (Scale.graphSize c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2097 := Oom.fuse_cancel _ _ _ _ _ _ q2096 q2085 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2098 := Oom.fuse_both _ _ _ _ _ _ q2097 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2099 := Oom.eq_le (Scale.graphSize c) _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
     let q2100 := Oom.L (Scale.graphExp c / c.H)
     have q2101 := Oom.fuse_right _ _ _ _ _ _ q2082 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2102 := Oom.fuse_left _ _ _ _ _ _ q2101 q2100 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2103 := Oom.fuse_cancel _ _ _ _ _ _ q2102 (Oom.L (Scale.graphSize c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2104 := Oom.fuse_both _ _ _ _ _ _ q2103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q2106 := Oom.L (Scale.graphExp c)
     have q2108 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (Scale.graphExp c / c.H))
     have q2110 := fun (q2105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2100 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q2106 Oom.dotZ))))) (q2107 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2100 Oom.dotZ))) => And.left q2108 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2100 _ _ _ (@Oom.Order.step _ _ q2106 _ _ _ rfl) rfl) q2105) q2107
     have q2111 := Oom.fuse_left _ _ _ _ _ _ q2101 q2106 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2112 := Oom.fuse_left _ _ _ _ _ _ q2111 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2113 := Oom.fuse_cancel _ _ _ _ _ _ q2112 q2100 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2114 := Oom.fuse_both _ _ _ _ _ _ q2113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2115 := Oom.fuse_cancel _ _ _ _ _ _ q2062 q277 (Int.ofNat 10) (Int.negSucc 9) rfl
     have q2116 := Oom.fuse_left _ _ _ _ _ _ q2115 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2117 := Oom.fuse_left _ _ _ _ _ _ q2116 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2118 := Oom.fuse_left _ _ _ _ _ _ q2117 q555 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2119 := Oom.fuse_left _ _ _ _ _ _ q2118 q2106 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2120 := Oom.fuse_cancel _ _ _ _ _ _ q2119 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2121 := Oom.fuse_both _ _ _ _ _ _ q2120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2122 := Oom.fuse_cancel _ _ _ _ _ _ q2041 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2123 := Oom.fuse_cancel _ _ _ _ _ _ q2122 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2124 := Oom.fuse_cancel _ _ _ _ _ _ q2123 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2125 := Oom.fuse_cancel _ _ _ _ _ _ q2124 q2106 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2126 := Oom.fuse_both _ _ _ _ _ _ q2125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q2127 := Oom.L (c.E * c.s ^ shield 400)
     have q2128 := Oom.fuse_right _ _ _ _ _ _ q2030 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2129 := Oom.fuse_right _ _ _ _ _ _ q2128 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2130 := Oom.fuse_right _ _ _ _ _ _ q2129 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2131 := Oom.fuse_left _ _ _ _ _ _ q2130 q2127 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2132 := Oom.fuse_cancel _ _ _ _ _ _ q2131 q2106 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2133 := Oom.fuse_both _ _ _ _ _ _ q2132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q2135 := Oom.L (c.s ^ shield 400)
     have q2138 := fun (q2134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2127 (Oom.dot (Int.ofNat 1) q2135 (Oom.dot (Int.ofNat 1) q617 Oom.dotZ))))) (q2136 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q2127 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2127 _ _ _ (@Oom.Order.step _ _ q617 q2135 _ _ rfl) rfl) q2134) q2136
     have q2139 := Oom.fuse_left _ _ _ _ _ _ q2130 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2140 := Oom.fuse_left _ _ _ _ _ _ q2139 q2135 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2141 := Oom.fuse_cancel _ _ _ _ _ _ q2140 q2127 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2142 := Oom.fuse_both _ _ _ _ _ _ q2141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2143 := Oom.fuse_both _ _ _ _ _ _ q53 q141 (Int.negSucc 395) (Int.ofNat 400) (Int.ofNat 4) rfl
     have q2144 := Oom.fuse_left _ _ _ _ _ _ q2143 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2145 := Oom.fuse_left _ _ _ _ _ _ q2144 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2146 := Oom.fuse_left _ _ _ _ _ _ q2145 q555 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2147 := Oom.fuse_left _ _ _ _ _ _ q2146 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2148 := Oom.fuse_cancel _ _ _ _ _ _ q2147 q2135 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2149 := Oom.fuse_both _ _ _ _ _ _ q2148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2150 := Oom.fuse_cancel _ _ _ _ _ _ q53 q141 (Int.ofNat 4) (Int.negSucc 3) rfl
     have q2151 := Oom.fuse_cancel _ _ _ _ _ _ q2150 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2152 := Oom.fuse_cancel _ _ _ _ _ _ q2151 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2153 := Oom.fuse_cancel _ _ _ _ _ _ q2152 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2154 := Oom.fuse_cancel _ _ _ _ _ _ q2153 q617 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2155 := Oom.fuse_both _ _ _ _ _ _ q2154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2156 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
     have q2157 := Oom.fuse_right _ _ _ _ _ _ q47 q141 (Int.negSucc 3) (Int.ofNat 4) rfl
     have q2158 := Oom.fuse_right _ _ _ _ _ _ q2157 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2159 := Oom.fuse_right _ _ _ _ _ _ q2158 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2160 := Oom.fuse_right _ _ _ _ _ _ q2159 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2161 := Oom.fuse_left _ _ _ _ _ _ q2160 q648 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2162 := Oom.fuse_cancel _ _ _ _ _ _ q2161 q617 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2163 := Oom.fuse_both _ _ _ _ _ _ q2162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2166 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
     have q2168 := fun (q2164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q648 (Oom.dot (Int.ofNat 1) q660 (Oom.dot (Int.ofNat 1) (Oom.L c.T) Oom.dotZ))))) (q2165 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU q649)) => And.left q2166 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q648 _ _ _ (@Oom.Order.step _ _ _ q660 _ _ rfl) rfl) q2164) q2165
     have q2169 := Oom.fuse_left _ _ _ _ _ _ q2158 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2170 := Oom.fuse_right _ _ _ _ _ _ q2169 q347 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2171 := Oom.fuse_right _ _ _ _ _ _ q2170 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2172 := Oom.fuse_left _ _ _ _ _ _ q2171 q660 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2173 := Oom.fuse_cancel _ _ _ _ _ _ q2172 q648 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2174 := Oom.fuse_both _ _ _ _ _ _ q2173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2175 := Oom.fuse_left _ _ _ _ _ _ q2150 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2176 := Oom.fuse_left _ _ _ _ _ _ q2175 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2177 := Oom.fuse_cancel _ _ _ _ _ _ q2176 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2178 := Oom.fuse_cancel _ _ _ _ _ _ q2177 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2179 := Oom.fuse_cancel _ _ _ _ _ _ q2178 q660 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2180 := Oom.fuse_both _ _ _ _ _ _ q2179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2181 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
     have q2182 := Oom.fuse_right _ _ _ _ _ _ q47 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2183 := Oom.fuse_left _ _ _ _ _ _ q2182 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2184 := Oom.fuse_cancel _ _ _ _ _ _ q2183 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2185 := Oom.fuse_both _ _ _ _ _ _ q2184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2186 := Oom.fuse_cancel _ _ _ _ _ _ q53 q312 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2187 := Oom.fuse_cancel _ _ _ _ _ _ q2186 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2188 := Oom.fuse_both _ _ _ _ _ _ q2187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2189 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
     have q2190 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q312 Oom.dotZ)) :) q2189
     have q2191 := Oom.fuse_pos _ _ _ _ _ _ q2188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2190
     have q2192 := Oom.fuse_neg _ _ _ _ _ _ q2185 rfl rfl rfl false false q2191
     have q2193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.T) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q2181 q2192
     have q2194 := Oom.fuse_cancel _ _ _ _ _ _ q2186 (Oom.L c.T) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2195 := Oom.fuse_both _ _ _ _ _ _ q2194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2196 := Oom.fuse_pos _ _ _ _ _ _ q2195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2193)
     have q2197 := Oom.fuse_right _ _ _ _ _ _ q2157 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2198 := Oom.fuse_right _ _ _ _ _ _ q2197 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2199 := Oom.fuse_left _ _ _ _ _ _ q2198 q697 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2200 := Oom.fuse_cancel _ _ _ _ _ _ q2199 q660 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2201 := Oom.fuse_both _ _ _ _ _ _ q2200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2202 := Oom.fuse_cancel _ _ _ _ _ _ q2150 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2203 := Oom.fuse_cancel _ _ _ _ _ _ q2202 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2204 := Oom.fuse_cancel _ _ _ _ _ _ q2203 q697 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2205 := Oom.fuse_both _ _ _ _ _ _ q2204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2209 := fun (q2206 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q697 (Oom.dot (Int.negSucc 0) q711 (Oom.dot (Int.ofNat 1) q712 Oom.dotZ))))) (q2207 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU q698)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q697 _ _ _ (@Oom.Order.step _ _ q712 q711 _ _ rfl) rfl) q2206) q2207
     have q2210 := Oom.fuse_left _ _ _ _ _ _ q2198 q712 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2211 := Oom.fuse_left _ _ _ _ _ _ q2210 q711 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2212 := Oom.fuse_cancel _ _ _ _ _ _ q2211 q697 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2213 := Oom.fuse_both _ _ _ _ _ _ q2212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2214 := Oom.fuse_left _ _ _ _ _ _ q2150 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2215 := Oom.fuse_left _ _ _ _ _ _ q2214 q555 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2216 := Oom.fuse_left _ _ _ _ _ _ q2215 q712 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2217 := Oom.fuse_cancel _ _ _ _ _ _ q2216 q711 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2218 := Oom.fuse_both _ _ _ _ _ _ q2217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2219 := Oom.fuse_cancel _ _ _ _ _ _ q53 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2220 := Oom.fuse_cancel _ _ _ _ _ _ q2219 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2221 := Oom.fuse_cancel _ _ _ _ _ _ q2220 q712 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2222 := Oom.fuse_both _ _ _ _ _ _ q2221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2225 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q696 * c.h))
     have q2227 := fun (q2223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q712 (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.ofNat 1) (Oom.L q696) Oom.dotZ))))) (q2224 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU q713)) => And.left q2225 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q712 _ _ _ (@Oom.Order.step _ _ _ q555 _ _ rfl) rfl) q2223) q2224
     have q2228 := Oom.fuse_right _ _ _ _ _ _ q47 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2229 := Oom.fuse_left _ _ _ _ _ _ q2228 (Oom.L q696) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2230 := Oom.fuse_cancel _ _ _ _ _ _ q2229 q555 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2231 := Oom.fuse_cancel _ _ _ _ _ _ q2230 q712 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2232 := Oom.fuse_both _ _ _ _ _ _ q2231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2233 := Oom.fuse_neg _ _ _ _ _ _ q2232 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q2219 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_up _ q696 (@Eq.refl ℕ q696))))
     have q2234 := Oom.fuse_left _ _ _ _ _ _ q794 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 199999999999999999) rfl
     have q2235 := Oom.fuse_right _ _ _ _ _ _ q2234 q312 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999) rfl
     have q2236 := Oom.fuse_cancel _ _ _ _ _ _ q2235 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2237 := Oom.fuse_both _ _ _ _ _ _ q2236 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
     have q2238 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000) (Int.ofNat 1)
     have q2239 := Oom.fuse_left _ _ _ _ _ _ q2238 q59 (Int.negSucc 199999999999999999) (Int.negSucc 199999999999999999) rfl
     have q2240 := Oom.fuse_right _ _ _ _ _ _ q2239 q277 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999) rfl
     have q2241 := Oom.fuse_cancel _ _ _ _ _ _ q2240 q312 (Int.negSucc 49999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2242 := Oom.fuse_both _ _ _ _ _ _ q2241 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
     have q2243 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000) (Int.ofNat 1)
     have q2244 := Oom.fuse_left _ _ _ _ _ _ q2243 q59 (Int.negSucc 199999999999999999) (Int.negSucc 199999999999999999) rfl
     have q2245 := Oom.fuse_right _ _ _ _ _ _ q2244 q217 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
     have q2246 := Oom.fuse_cancel _ _ _ _ _ _ q2245 q277 (Int.negSucc 49999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2247 := Oom.fuse_both _ _ _ _ _ _ q2246 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
     have q2248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q2249 := Oom.fuse_left _ _ _ _ _ _ q2248 q59 (Int.negSucc 199999999999999999) (Int.negSucc 199999999999999999) (@Eq.refl ℤ (Int.negSucc 199999999999999999))
     have q2250 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999)
     have q2251 := Oom.fuse_right _ _ _ _ _ _ q2249 q141 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999) q2250
     have q2252 := Oom.fuse_cancel _ _ _ _ _ _ q2251 q217 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2253 := Oom.fuse_both _ _ _ _ _ _ q2252 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
     have q2254 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q2255 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999)
     have q2256 := Oom.fuse_both _ _ _ _ _ _ q2254 q59 (Int.negSucc 199999999999999999) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999) q2255
     have q2257 := Oom.fuse_cancel _ _ _ _ _ _ q2256 q141 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2258 := Oom.fuse_both _ _ _ _ _ _ q2257 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q2259 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000) (Int.ofNat 1)
     have q2260 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999999999999999999999999999999999999999)
     have q2261 := Oom.fuse_right _ _ _ _ _ _ q2259 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999999999999999999999999999999999999999) q2260
     have q2262 := Oom.fuse_cancel _ _ _ _ _ _ q2261 q59 (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2263 := Oom.fuse_both _ _ _ _ _ _ q2262 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q2264 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000)
       (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
     have q2265 := Oom.fuse_cancel _ _ _ _ _ _ q2264 q10 (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q2266 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
     have q2267 := Oom.fuse_both _ _ _ _ _ _ q2265 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2266
     have q2268 := Oom.fuse_pos _ _ _ _ _ _ q2267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2269 := Oom.fuse_pos _ _ _ _ _ _ q2263 rfl rfl rfl true _ q2268 q772
     have q2270 := Oom.fuse_pos _ _ _ _ _ _ q2258 rfl rfl rfl true _ q2269 q774
     have q2271 := Oom.fuse_pos _ _ _ _ _ _ q2253 rfl rfl rfl true _ q2270 q776
     have q2272 := Oom.fuse_pos _ _ _ _ _ _ q2247 rfl rfl rfl true _ q2271 q778
     have q2273 := Oom.fuse_pos _ _ _ _ _ _ q2242 rfl rfl rfl true _ q2272 q780
     have q2274 := Oom.fuse_pos _ _ _ _ _ _ q2237 rfl rfl rfl true _ q2273 q782
     have q2275 := Oom.fuse_left _ _ _ _ _ _ q889 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2276 := Oom.fuse_cancel _ _ _ _ _ _ q2275 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2277 := Oom.fuse_both _ _ _ _ _ _ q2276 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2278 := Oom.fuse_pos _ _ _ _ _ _ q2277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2274 q899
     have q2279 := Oom.fuse_right _ _ _ _ _ _ q2228 q555 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2280 := Oom.fuse_cancel _ _ _ _ _ _ q2279 q712 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2281 := Oom.fuse_both _ _ _ _ _ _ q2280 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2282 := Oom.fuse_neg _ _ _ _ _ _ q2281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2278
     have q2283 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2227 q2233 q2282)
     have q2284 := Oom.fuse_pos _ _ _ _ _ _ q2222 rfl rfl rfl true _ Oom.miss_zero q2283
     have q2285 := Oom.fuse_pos _ _ _ _ _ _ q2218 rfl rfl rfl true _ q2284 (Oom.FM.Forward.toHolds _ _ q972)
     have q2286 := Oom.fuse_neg _ _ _ _ _ _ q2213 rfl rfl rfl false false q2285
     have q2287 := Oom.fuse_pos _ _ _ _ _ _ q1054 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q142 _ q1059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q60 _ q1064 (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q12 _ q1068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766) q772) q774) q776
     have q2288 := Oom.fuse_pos _ _ _ _ _ _ q1048 rfl rfl rfl true _ q2287 q778
     have q2289 := Oom.fuse_pos _ _ _ _ _ _ q1041 rfl rfl rfl true _ q2288 q780
     have q2290 := Oom.fuse_pos _ _ _ _ _ _ q1034 rfl rfl rfl true _ q2289 q782
     have q2291 := Oom.fuse_pos _ _ _ _ _ _ q1028 rfl rfl rfl true _ q2290 q899
     have q2292 := Oom.fuse_cancel _ _ _ _ _ _ q2198 q697 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2293 := Oom.fuse_both _ _ _ _ _ _ q2292 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2294 := Oom.fuse_neg _ _ _ _ _ _ q2293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2291
     have q2295 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2209 q2286 q2294)
     have q2296 := Oom.fuse_pos _ _ _ _ _ _ q2205 rfl rfl rfl true _ Oom.miss_zero q2295
     have q2297 := Oom.fuse_neg _ _ _ _ _ _ q2201 rfl rfl rfl false false q2296
     have q2298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q660 (Oom.dot (Int.ofNat 1) q697 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (Scale.P_eq c))) q2297
     have q2299 := Oom.fuse_pos _ _ _ _ _ _ q2180 rfl rfl rfl true _ q2196 (Oom.FM.Forward.toHolds _ _ q2298)
     have q2300 := Oom.fuse_neg _ _ _ _ _ _ q2174 rfl rfl rfl false false q2299
     have q2301 := Oom.fuse_left _ _ _ _ _ _ q1025 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2302 := Oom.fuse_left _ _ _ _ _ _ q2301 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2303 := Oom.fuse_cancel _ _ _ _ _ _ q2302 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2304 := Oom.fuse_both _ _ _ _ _ _ q2303 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2305 := Oom.fuse_left _ _ _ _ _ _ q53 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 3999999999999999999) rfl
     have q2306 := Oom.fuse_left _ _ _ _ _ _ q2305 q141 (Int.ofNat 4) (Int.ofNat 4) rfl
     have q2307 := Oom.fuse_both _ _ _ _ _ _ q2306 q312 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
     have q2308 := Oom.fuse_cancel _ _ _ _ _ _ q2307 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2309 := Oom.fuse_both _ _ _ _ _ _ q2308 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
     have q2310 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 4)
     have q2311 := Oom.fuse_left _ _ _ _ _ _ q2310 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q2312 := Oom.fuse_left _ _ _ _ _ _ q2311 q141 (Int.ofNat 4) (Int.ofNat 1) rfl
     have q2313 := Oom.fuse_right _ _ _ _ _ _ q2312 q277 (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999999) q1835
     have q2314 := Oom.fuse_cancel _ _ _ _ _ _ q2313 q312 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
     have q2315 := Oom.fuse_both _ _ _ _ _ _ q2314 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q2316 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000250000000000000000) (Int.ofNat 1)
     have q2317 := Oom.fuse_left _ _ _ _ _ _ q2316 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q2318 := Oom.fuse_left _ _ _ _ _ _ q2317 q141 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2319 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999999999999999999999999)
     have q2320 := Oom.fuse_right _ _ _ _ _ _ q2318 q217 (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999999999999999999999999) q2319
     have q2321 := Oom.fuse_cancel _ _ _ _ _ _ q2320 q277 (Int.negSucc 250000000000000000249999999999999999) (Int.ofNat 1) rfl
     have q2322 := Oom.fuse_both _ _ _ _ _ _ q2321 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q2323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000250000000000000000000000000000000000) (Int.ofNat 1)
     have q2324 := Oom.fuse_left _ _ _ _ _ _ q2323 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q2325 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999998)
     have q2326 := Oom.fuse_both _ _ _ _ _ _ q2324 q141 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999998) q2325
     have q2327 := Oom.fuse_cancel _ _ _ _ _ _ q2326 q217 (Int.negSucc 250000000000000000249999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2328 := Oom.fuse_both _ _ _ _ _ _ q2327 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q2329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999999999999999999999999999999999999999999) (Int.ofNat 5)
     have q2330 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999999000000000000000000999999999999999999)
     have q2331 := Oom.fuse_both _ _ _ _ _ _ q2329 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999999) q2330
     have q2332 := Oom.fuse_cancel _ _ _ _ _ _ q2331 q141 (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2333 := Oom.fuse_both _ _ _ _ _ _ q2332 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 14))
     have q2334 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000200000000000000000) (Int.ofNat 1)
     have q2335 := @Eq.refl ℤ (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999)
     have q2336 := Oom.fuse_right _ _ _ _ _ _ q2334 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) q2335
     have q2337 := Oom.fuse_cancel _ _ _ _ _ _ q2336 q59 (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2338 := Oom.fuse_both _ _ _ _ _ _ q2337 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q2339 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000)
       (Int.ofNat 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
     have q2340 := Oom.fuse_cancel _ _ _ _ _ _ q2339 q10 (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q2341 := @Eq.refl ℤ (Int.negSucc 50000000000000000049999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
     have q2342 := Oom.fuse_both _ _ _ _ _ _ q2340 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2341
     have q2343 := Oom.fuse_pos _ _ _ _ _ _ q2342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2344 := Oom.fuse_pos _ _ _ _ _ _ q2338 rfl rfl rfl true _ q2343 q772
     have q2345 := Oom.fuse_pos _ _ _ _ _ _ q2333 rfl rfl rfl true _ q2344 q774
     have q2346 := Oom.fuse_pos _ _ _ _ _ _ q2328 rfl rfl rfl true _ q2345 q776
     have q2347 := Oom.fuse_pos _ _ _ _ _ _ q2322 rfl rfl rfl true _ q2346 q778
     have q2348 := Oom.fuse_pos _ _ _ _ _ _ q2315 rfl rfl rfl true _ q2347 q780
     have q2349 := Oom.fuse_pos _ _ _ _ _ _ q2309 rfl rfl rfl true _ q2348 q782
     have q2350 := Oom.fuse_pos _ _ _ _ _ _ q2304 rfl rfl rfl true _ q2349 q899
     have q2351 := Oom.fuse_cancel _ _ _ _ _ _ q2160 q648 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2352 := Oom.fuse_both _ _ _ _ _ _ q2351 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2353 := Oom.fuse_neg _ _ _ _ _ _ q2352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2350
     have q2354 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2168 q2300 q2353)
     have q2355 := Oom.fuse_cancel _ _ _ _ _ _ q2153 q648 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2356 := Oom.fuse_both _ _ _ _ _ _ q2355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2357 := Oom.fuse_pos _ _ _ _ _ _ q2356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2354
     have q2358 := Oom.fuse_neg _ _ _ _ _ _ q2163 rfl rfl rfl false false q2357
     have q2359 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q617 (Oom.dot (Int.ofNat 1) q648 Oom.dotZ)))) _ q2156 q2358
     have q2360 := Oom.fuse_pos _ _ _ _ _ _ q2155 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2359)
     have q2361 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 400 :)) _ (shield_eq 400) (@Eq.refl Bool true)
     have q2362 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
     have q2363 := Oom.fuse_right _ _ _ _ _ _ q2362 q141 (Int.ofNat 400) (Int.negSucc 0) rfl
     have q2364 := Oom.fuse_left _ _ _ _ _ _ q2363 q906 (Int.ofNat 400) (Int.ofNat 1) rfl
     have q2365 := Oom.fuse_cancel _ _ _ _ _ _ q2364 q2135 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2366 := Oom.fuse_both _ _ _ _ _ _ q2365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2367 := Oom.fuse_neg _ _ _ _ _ _ q2366 rfl rfl rfl false false q925
     have q2368 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 1)
     have q2369 := Oom.fuse_right _ _ _ _ _ _ q2368 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999) rfl
     have q2370 := Oom.fuse_cancel _ _ _ _ _ _ q2369 q141 (Int.negSucc 399) (Int.ofNat 1) rfl
     have q2371 := Oom.fuse_both _ _ _ _ _ _ q2370 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2372 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000) (Int.ofNat 1)
     have q2373 := Oom.fuse_right _ _ _ _ _ _ q2372 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q2374 := Oom.fuse_cancel _ _ _ _ _ _ q2373 q59 (Int.negSucc 399999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2375 := Oom.fuse_both _ _ _ _ _ _ q2374 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2376 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q2377 := Oom.fuse_cancel _ _ _ _ _ _ q2376 q10 (Int.negSucc 399999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2378 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q2379 := Oom.fuse_both _ _ _ _ _ _ q2377 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2378
     have q2380 := Oom.fuse_pos _ _ _ _ _ _ q2379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2381 := Oom.fuse_pos _ _ _ _ _ _ q2375 rfl rfl rfl true _ q2380 q772
     have q2382 := Oom.fuse_pos _ _ _ _ _ _ q2371 rfl rfl rfl true _ q2381 q774
     have q2383 := Oom.fuse_right _ _ _ _ _ _ q47 q141 (Int.ofNat 400) (Int.negSucc 399) rfl
     have q2384 := Oom.fuse_cancel _ _ _ _ _ _ q2383 q2135 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2385 := Oom.fuse_both _ _ _ _ _ _ q2384 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q2386 := Oom.fuse_neg _ _ _ _ _ _ q2385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2382
     have q2387 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2135 (Oom.dot (Int.ofNat 400) q906 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q2135 Oom.dotZ))) _ q2361 q2367 q2386
     have q2388 := Oom.fuse_pos _ _ _ _ _ _ q2149 rfl rfl rfl true _ q2360 (Oom.FM.Forward.toHolds _ _ q2387)
     have q2389 := Oom.fuse_neg _ _ _ _ _ _ q2142 rfl rfl rfl false false q2388
     have q2390 := Oom.fuse_left _ _ _ _ _ _ q889 q141 (Int.negSucc 395) (Int.negSucc 395) rfl
     have q2391 := Oom.fuse_left _ _ _ _ _ _ q2390 q312 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2392 := Oom.fuse_left _ _ _ _ _ _ q2391 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2393 := Oom.fuse_cancel _ _ _ _ _ _ q2392 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2394 := Oom.fuse_both _ _ _ _ _ _ q2393 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
     have q2395 := Oom.fuse_left _ _ _ _ _ _ q2305 q141 (Int.negSucc 395) (Int.negSucc 395) rfl
     have q2396 := Oom.fuse_both _ _ _ _ _ _ q2395 q312 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
     have q2397 := Oom.fuse_cancel _ _ _ _ _ _ q2396 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2398 := Oom.fuse_both _ _ _ _ _ _ q2397 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2399 := Oom.fuse_left _ _ _ _ _ _ q2311 q141 (Int.negSucc 395) (Int.negSucc 98) rfl
     have q2400 := Oom.fuse_right _ _ _ _ _ _ q2399 q277 (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999999) q1835
     have q2401 := Oom.fuse_cancel _ _ _ _ _ _ q2400 q312 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2402 := Oom.fuse_both _ _ _ _ _ _ q2401 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 59))
     have q2403 := Oom.fuse_left _ _ _ _ _ _ q2317 q141 (Int.negSucc 98) (Int.negSucc 98) rfl
     have q2404 := Oom.fuse_right _ _ _ _ _ _ q2403 q217 (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999999999999999999999999) q2319
     have q2405 := Oom.fuse_cancel _ _ _ _ _ _ q2404 q277 (Int.negSucc 250000000000000000249999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2406 := Oom.fuse_both _ _ _ _ _ _ q2405 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
     have q2407 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000250000000000000000000000000000000000000000000000000099) (Int.ofNat 15)
     have q2408 := @Eq.refl ℤ (Int.negSucc 250000000000000000250000000000000000000000000000000000000000000000000099000000000000000000999999999999999999)
     have q2409 := Oom.fuse_both _ _ _ _ _ _ q2407 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333399999999999999999) q2408
     have q2410 := Oom.fuse_cancel _ _ _ _ _ _ q2409 q141 (Int.negSucc 250000000000000000250000000000000000000000000000000000000000000000000098) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2411 := Oom.fuse_both _ _ _ _ _ _ q2410 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 14))
     have q2412 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333400000000000000000) (Int.ofNat 1)
     have q2413 := @Eq.refl ℤ (Int.negSucc 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333399999999999999999999999999999999999999999999999999999)
     have q2414 := Oom.fuse_right _ _ _ _ _ _ q2412 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333399999999999999999999999999999999999999999999999999999) q2413
     have q2415 := Oom.fuse_cancel _ _ _ _ _ _ q2414 q59 (Int.negSucc 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333399999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2416 := Oom.fuse_both _ _ _ _ _ _ q2415 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2417 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333400000000000000000000000000000000000000000000000000000)
       (Int.ofNat 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333400000000000000000000000000000000000000000000000000000000000000000000001)
     have q2418 := Oom.fuse_cancel _ _ _ _ _ _ q2417 q10 (Int.negSucc 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333399999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q2419 := @Eq.refl ℤ (Int.negSucc 16666666666666666683333333333333333333333333333333333333333333333333339933333333333333333400000000000000000000000000000000000000000000000000000000000000000000000)
     have q2420 := Oom.fuse_both _ _ _ _ _ _ q2418 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2419
     have q2421 := Oom.fuse_pos _ _ _ _ _ _ q2420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2422 := Oom.fuse_pos _ _ _ _ _ _ q2416 rfl rfl rfl true _ q2421 q772
     have q2423 := Oom.fuse_pos _ _ _ _ _ _ q2411 rfl rfl rfl true _ q2422 q774
     have q2424 := Oom.fuse_both _ _ _ _ _ _ q2324 q141 (Int.negSucc 98) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000250000000000000000000000000000000000000000000000000098) rfl
     have q2425 := Oom.fuse_cancel _ _ _ _ _ _ q2424 q217 (Int.negSucc 250000000000000000249999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2426 := Oom.fuse_both _ _ _ _ _ _ q2425 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
     have q2427 := Oom.fuse_pos _ _ _ _ _ _ q2426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2423 q776
     have q2428 := Oom.fuse_pos _ _ _ _ _ _ q2406 rfl rfl rfl true _ q2427 q778
     have q2429 := Oom.fuse_pos _ _ _ _ _ _ q2402 rfl rfl rfl true _ q2428 q780
     have q2430 := Oom.fuse_pos _ _ _ _ _ _ q2398 rfl rfl rfl true _ q2429 q782
     have q2431 := Oom.fuse_pos _ _ _ _ _ _ q2394 rfl rfl rfl true _ q2430 q899
     have q2432 := Oom.fuse_cancel _ _ _ _ _ _ q2130 q2127 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2433 := Oom.fuse_both _ _ _ _ _ _ q2432 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2434 := Oom.fuse_neg _ _ _ _ _ _ q2433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2431
     have q2435 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2138 q2389 q2434)
     have q2436 := Oom.fuse_cancel _ _ _ _ _ _ q2124 q2127 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2437 := Oom.fuse_both _ _ _ _ _ _ q2436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2438 := Oom.fuse_pos _ _ _ _ _ _ q2437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2435
     have q2439 := Oom.fuse_neg _ _ _ _ _ _ q2133 rfl rfl rfl false false q2438
     have q2440 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2106 (Oom.dot (Int.ofNat 1) q2127 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q2439
     have q2441 := Oom.fuse_pos _ _ _ _ _ _ q2126 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2440)
     have q2444 := fun (q2442 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dH)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
       (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2442)
     have q2445 := Oom.fuse_right _ _ _ _ _ _ q47 q277 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q2446 := Oom.fuse_left _ _ _ _ _ _ q2445 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2447 := Oom.fuse_cancel _ _ _ _ _ _ q2446 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2448 := Oom.fuse_both _ _ _ _ _ _ q2447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2449 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
     have q2452 := fun (q2450 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
       (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2450)
     have q2453 := Oom.fuse_cancel _ _ _ _ _ _ q53 q277 (Int.ofNat 10) (Int.negSucc 9) rfl
     have q2454 := Oom.fuse_cancel _ _ _ _ _ _ q2453 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2455 := Oom.fuse_both _ _ _ _ _ _ q2454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2456 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
     have q2457 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q277 Oom.dotZ))) q2456
     have q2458 := Oom.fuse_pos _ _ _ _ _ _ q2455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2457
     have q2459 := Oom.fuse_left _ _ _ _ _ _ q2445 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2460 := Oom.fuse_cancel _ _ _ _ _ _ q2459 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2461 := Oom.fuse_both _ _ _ _ _ _ q2460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2462 := Oom.fuse_neg _ _ _ _ _ _ q2461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2458
     have q2463 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2452 q2462)
     have q2464 := Oom.fuse_cancel _ _ _ _ _ _ q2453 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2465 := Oom.fuse_both _ _ _ _ _ _ q2464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2466 := Oom.fuse_pos _ _ _ _ _ _ q2465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2463
     have q2467 := Oom.fuse_left _ _ _ _ _ _ q2445 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2468 := Oom.fuse_cancel _ _ _ _ _ _ q2467 (Oom.L (2 ^ c.dH) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2469 := Oom.fuse_both _ _ _ _ _ _ q2468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2470 := Oom.fuse_neg _ _ _ _ _ _ q2469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2466
     have q2471 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dH)) (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ))) :) _ q2449 q2470
     have q2472 := Oom.fuse_cancel _ _ _ _ _ _ q2453 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2473 := Oom.fuse_both _ _ _ _ _ _ q2472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2474 := Oom.fuse_pos _ _ _ _ _ _ q2473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2471)
     have q2475 := Oom.fuse_neg _ _ _ _ _ _ q2448 rfl rfl rfl false false q2474
     have q2476 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2444 q2475)
     have q2477 := Oom.fuse_pos _ _ _ _ _ _ q2121 rfl rfl rfl true _ q2441 q2476
     have q2478 := Oom.fuse_neg _ _ _ _ _ _ q2114 rfl rfl rfl false false q2477
     have q2479 := Oom.fuse_left _ _ _ _ _ _ q2390 q277 (Int.ofNat 10) (Int.ofNat 10) rfl
     have q2480 := Oom.fuse_left _ _ _ _ _ _ q2479 q312 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2481 := Oom.fuse_left _ _ _ _ _ _ q2480 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2482 := Oom.fuse_cancel _ _ _ _ _ _ q2481 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2483 := Oom.fuse_both _ _ _ _ _ _ q2482 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
     have q2484 := Oom.fuse_left _ _ _ _ _ _ q2395 q277 (Int.ofNat 10) (Int.ofNat 10) rfl
     have q2485 := Oom.fuse_both _ _ _ _ _ _ q2484 q312 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
     have q2486 := Oom.fuse_cancel _ _ _ _ _ _ q2485 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2487 := Oom.fuse_both _ _ _ _ _ _ q2486 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2488 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
     have q2489 := Oom.fuse_left _ _ _ _ _ _ q2488 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 1999999999999999999) rfl
     have q2490 := Oom.fuse_left _ _ _ _ _ _ q2489 q141 (Int.negSucc 395) (Int.negSucc 197) rfl
     have q2491 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989)
     have q2492 := Oom.fuse_both _ _ _ _ _ _ q2490 q277 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000499999999999999994) q2491
     have q2493 := Oom.fuse_cancel _ _ _ _ _ _ q2492 q312 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
     have q2494 := Oom.fuse_both _ _ _ _ _ _ q2493 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 29) rfl
     have q2495 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000499999999999999995) (Int.ofNat 2)
     have q2496 := Oom.fuse_left _ _ _ _ _ _ q2495 q59 (Int.negSucc 1999999999999999999) (Int.negSucc 999999999999999999) rfl
     have q2497 := Oom.fuse_left _ _ _ _ _ _ q2496 q141 (Int.negSucc 197) (Int.negSucc 98) rfl
     have q2498 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999994999999999999999999)
     have q2499 := Oom.fuse_right _ _ _ _ _ _ q2497 q217 (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997499999999999999999) q2498
     have q2500 := Oom.fuse_cancel _ _ _ _ _ _ q2499 q277 (Int.negSucc 500000000000000000499999999999999994) (Int.ofNat 1) rfl
     have q2501 := Oom.fuse_both _ _ _ _ _ _ q2500 Oom.dotU (Int.negSucc 29) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q2502 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000000000000) (Int.ofNat 1)
     have q2503 := Oom.fuse_left _ _ _ _ _ _ q2502 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q2504 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000000000000000000000000000098)
     have q2505 := Oom.fuse_both _ _ _ _ _ _ q2503 q141 (Int.negSucc 98) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000000000000000000000000000098) q2504
     have q2506 := Oom.fuse_cancel _ _ _ _ _ _ q2505 q217 (Int.negSucc 250000000000000000249999999999999997499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2507 := Oom.fuse_both _ _ _ _ _ _ q2506 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
     have q2508 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000000000000000000000000000099) (Int.ofNat 5)
     have q2509 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000000000000000000000000000099000000000000000000999999999999999999)
     have q2510 := Oom.fuse_both _ _ _ _ _ _ q2508 q59 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000199999999999999999) q2509
     have q2511 := Oom.fuse_cancel _ _ _ _ _ _ q2510 q141 (Int.negSucc 250000000000000000249999999999999997500000000000000000000000000000000098) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2512 := Oom.fuse_both _ _ _ _ _ _ q2511 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 14))
     have q2513 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000200000000000000000) (Int.ofNat 1)
     have q2514 := @Eq.refl ℤ (Int.negSucc 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000199999999999999999999999999999999999999999999999999999)
     have q2515 := Oom.fuse_right _ _ _ _ _ _ q2513 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000199999999999999999999999999999999999999999999999999999) q2514
     have q2516 := Oom.fuse_cancel _ _ _ _ _ _ q2515 q59 (Int.negSucc 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000199999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2517 := Oom.fuse_both _ _ _ _ _ _ q2516 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q2518 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000200000000000000000000000000000000000000000000000000000)
       (Int.ofNat 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
     have q2519 := Oom.fuse_cancel _ _ _ _ _ _ q2518 q10 (Int.negSucc 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000199999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
       (Int.ofNat 0))
     have q2520 := @Eq.refl ℤ (Int.negSucc 50000000000000000049999999999999999500000000000000000000000000000000019800000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
     have q2521 := Oom.fuse_both _ _ _ _ _ _ q2519 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2520
     have q2522 := Oom.fuse_pos _ _ _ _ _ _ q2521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2523 := Oom.fuse_pos _ _ _ _ _ _ q2517 rfl rfl rfl true _ q2522 q772
     have q2524 := Oom.fuse_pos _ _ _ _ _ _ q2512 rfl rfl rfl true _ q2523 q774
     have q2525 := Oom.fuse_pos _ _ _ _ _ _ q2507 rfl rfl rfl true _ q2524 q776
     have q2526 := Oom.fuse_pos _ _ _ _ _ _ q2501 rfl rfl rfl true _ q2525 q778
     have q2527 := Oom.fuse_pos _ _ _ _ _ _ q2494 rfl rfl rfl true _ q2526 q780
     have q2528 := Oom.fuse_pos _ _ _ _ _ _ q2487 rfl rfl rfl true _ q2527 q782
     have q2529 := Oom.fuse_pos _ _ _ _ _ _ q2483 rfl rfl rfl true _ q2528 q899
     have q2530 := Oom.fuse_cancel _ _ _ _ _ _ q2101 q2100 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2531 := Oom.fuse_both _ _ _ _ _ _ q2530 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2532 := Oom.fuse_neg _ _ _ _ _ _ q2531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2529
     have q2533 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2110 q2478 q2532)
     have q2534 := Oom.fuse_cancel _ _ _ _ _ _ q2075 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2535 := Oom.fuse_cancel _ _ _ _ _ _ q2534 q2100 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2536 := Oom.fuse_both _ _ _ _ _ _ q2535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2537 := Oom.fuse_pos _ _ _ _ _ _ q2536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2533
     have q2538 := Oom.fuse_neg _ _ _ _ _ _ q2104 rfl rfl rfl false false q2537
     have q2539 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Scale.graphSize c)) (Oom.dot (Int.ofNat 1) q2100 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2099) q2538
     have q2540 := Oom.fuse_cancel _ _ _ _ _ _ q2534 (Oom.L (Scale.graphSize c)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2541 := Oom.fuse_both _ _ _ _ _ _ q2540 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2542 := Oom.fuse_pos _ _ _ _ _ _ q2541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2539)
     have q2543 := Oom.fuse_neg _ _ _ _ _ _ q2098 rfl rfl rfl false false q2542
     have q2544 := Oom.fuse_left _ _ _ _ _ _ q2484 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2545 := Oom.fuse_left _ _ _ _ _ _ q2544 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2546 := Oom.fuse_cancel _ _ _ _ _ _ q2545 q1617 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2547 := Oom.fuse_both _ _ _ _ _ _ q2546 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2550 := fun (q2548 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1617 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Format.started c f) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q1617 _ _ rfl) q2548)
     have q2551 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2552 := Oom.fuse_cancel _ _ _ _ _ _ q2551 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2553 := Oom.fuse_both _ _ _ _ _ _ q2552 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2554 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2555 := Oom.fuse_both _ _ _ _ _ _ q2554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2556 := Oom.fuse_pos _ _ _ _ _ _ q2555 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q1615)
     have q2557 := Oom.fuse_neg _ _ _ _ _ _ q2553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2556
     have q2558 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2550 q2557)
     have q2559 := Oom.fuse_pos _ _ _ _ _ _ q2547 rfl rfl rfl true _ q2528 q2558
     have q2560 := Oom.fuse_left _ _ _ _ _ _ q2481 q1617 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2561 := Oom.fuse_cancel _ _ _ _ _ _ q2560 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2562 := Oom.fuse_both _ _ _ _ _ _ q2561 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2563 := Oom.fuse_pos _ _ _ _ _ _ q2562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2559 q899
     have q2564 := Oom.fuse_cancel _ _ _ _ _ _ q2084 q2085 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2565 := Oom.fuse_both _ _ _ _ _ _ q2564 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2566 := Oom.fuse_neg _ _ _ _ _ _ q2565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2563
     have q2567 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2093 q2543 q2566)
     have q2568 := Oom.fuse_cancel _ _ _ _ _ _ q2077 q2085 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2569 := Oom.fuse_both _ _ _ _ _ _ q2568 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2570 := Oom.fuse_pos _ _ _ _ _ _ q2569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2567
     have q2571 := Oom.fuse_neg _ _ _ _ _ _ q2088 rfl rfl rfl false false q2570
     have q2572 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2054 (Oom.dot (Int.ofNat 1) q2085 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.bases c f)) q2571
     have q2573 := Oom.fuse_pos _ _ _ _ _ _ q2079 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2572)
     let q2574 := Oom.L (Nat.card (Vec t.h × Vec (Press.lo c)) * Nat.card (Vec t.k))
     have q2575 := Oom.fuse_right _ _ _ _ _ _ q47 q217 (Int.negSucc 1999) (Int.ofNat 2000) rfl
     have q2576 := Oom.fuse_right _ _ _ _ _ _ q2575 q277 (Int.ofNat 10) (Int.negSucc 9) rfl
     have q2577 := Oom.fuse_right _ _ _ _ _ _ q2576 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2578 := Oom.fuse_left _ _ _ _ _ _ q2577 q2574 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2579 := Oom.fuse_cancel _ _ _ _ _ _ q2578 q2053 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2580 := Oom.fuse_both _ _ _ _ _ _ q2579 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2581 := Oom.fuse_cancel _ _ _ _ _ _ q53 q217 (Int.ofNat 2000) (Int.negSucc 1999) rfl
     have q2582 := Oom.fuse_cancel _ _ _ _ _ _ q2581 q277 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q2583 := Oom.fuse_cancel _ _ _ _ _ _ q2582 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2584 := Oom.fuse_cancel _ _ _ _ _ _ q2583 q2574 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2585 := Oom.fuse_both _ _ _ _ _ _ q2584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q2587 := Oom.L (Nat.card (Vec t.k))
     let q2588 := Oom.L (Nat.card (Vec t.h × Vec (Press.lo c)))
     have q2591 := fun (q2586 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2574 (Oom.dot (Int.ofNat 1) q2587 (Oom.dot (Int.ofNat 1) q2588 Oom.dotZ))))) (q2589 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q2574 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2574 _ _ _ (@Oom.Order.step _ _ q2588 q2587 _ _ rfl) rfl) q2586) q2589
     have q2592 := Oom.fuse_left _ _ _ _ _ _ q2577 q2588 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2593 := Oom.fuse_left _ _ _ _ _ _ q2592 q2587 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q2593 q2574 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2595 := Oom.fuse_both _ _ _ _ _ _ q2594 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2596 := Oom.fuse_left _ _ _ _ _ _ q53 q217 (Int.ofNat 2000) (Int.ofNat 2000) rfl
     have q2597 := Oom.fuse_left _ _ _ _ _ _ q2596 q277 (Int.negSucc 9) (Int.negSucc 9) rfl
     have q2598 := Oom.fuse_cancel _ _ _ _ _ _ q2597 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2599 := Oom.fuse_left _ _ _ _ _ _ q2598 q2588 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2600 := Oom.fuse_cancel _ _ _ _ _ _ q2599 q2587 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2601 := Oom.fuse_both _ _ _ _ _ _ q2600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q2603 := Oom.L (Nat.card (Vec t.h) * Nat.card (Vec (Press.lo c)))
     let q2604 := Oom.L (Nat.card (Vec (Press.lo c)))
     have q2607 := fun (q2602 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2603 (Oom.dot (Int.ofNat 1) q2604 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Vec t.h))) Oom.dotZ))))) (q2605 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2603 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2603 _ _ _ (@Oom.Order.step _ _ _ q2604 _ _ rfl) rfl) q2602) q2605
     have q2608 := Oom.fuse_left _ _ _ _ _ _ q2576 (Oom.L (Nat.card (Vec t.h))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2609 := Oom.fuse_left _ _ _ _ _ _ q2608 q2604 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q2610 := Oom.fuse_cancel _ _ _ _ _ _ q2609 q2603 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2611 := Oom.fuse_both _ _ _ _ _ _ q2610 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2612 := Oom.fuse_both _ _ _ _ _ _ q53 q217 (Int.ofNat 2000) (Int.negSucc 2019) (Int.negSucc 19) rfl
     have q2613 := Oom.fuse_cancel _ _ _ _ _ _ q2612 q277 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q2614 := Oom.fuse_left _ _ _ _ _ _ q2613 (Oom.L (Nat.card (Vec t.h))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2615 := Oom.fuse_cancel _ _ _ _ _ _ q2614 q2604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2616 := Oom.fuse_both _ _ _ _ _ _ q2615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2617 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.h))
     have q2618 := Oom.fuse_right _ _ _ _ _ _ q47 q217 (Int.ofNat 20) (Int.negSucc 19) rfl
     have q2619 := Oom.fuse_left _ _ _ _ _ _ q2618 (Oom.L (2 ^ t.h) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2620 := Oom.fuse_cancel _ _ _ _ _ _ q2619 (Oom.L (Nat.card (Vec t.h))) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2621 := Oom.fuse_both _ _ _ _ _ _ q2620 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2622 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ t.h :))
     have q2623 := Oom.eq_le (Press.hi c) _ (@Eq.refl ℕ (20 * c.dp))
     have q2624 := Oom.fuse_cancel _ _ _ _ _ _ q53 q217 (Int.negSucc 19) (Int.ofNat 20) rfl
     have q2625 := Oom.fuse_cancel _ _ _ _ _ _ q2624 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2626 := Oom.fuse_both _ _ _ _ _ _ q2625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2627 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
     have q2628 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) (Oom.dot (Int.ofNat 20) q217 Oom.dotZ))) q2627
     have q2629 := Oom.fuse_pos _ _ _ _ _ _ q2626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2628
     have q2630 := Oom.fuse_left _ _ _ _ _ _ q2618 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
     let q2631 := Oom.V (Press.hi c)
     have q2632 := Oom.fuse_cancel _ _ _ _ _ _ q2630 q2631 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2633 := Oom.fuse_both _ _ _ _ _ _ q2632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2634 := Oom.fuse_neg _ _ _ _ _ _ q2633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2629
     have q2635 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2631 (Oom.dot (Int.ofNat 1) (Oom.V (20 * c.dp)) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ q2623) q2634
     have q2636 := Oom.fuse_cancel _ _ _ _ _ _ q2624 q2631 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2637 := Oom.fuse_both _ _ _ _ _ _ q2636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2638 := Oom.fuse_pos _ _ _ _ _ _ q2637 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2635)
     have q2639 := Oom.fuse_left _ _ _ _ _ _ q2618 q2631 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2640 := Oom.fuse_cancel _ _ _ _ _ _ q2639 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2641 := Oom.fuse_both _ _ _ _ _ _ q2640 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2642 := Oom.fuse_neg _ _ _ _ _ _ q2641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2638
     have q2643 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) q2631 Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (@Format.high c f)) q2642
     have q2644 := Oom.fuse_cancel _ _ _ _ _ _ q2624 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2645 := Oom.fuse_both _ _ _ _ _ _ q2644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2646 := Oom.fuse_pos _ _ _ _ _ _ q2645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2643)
     have q2647 := Oom.fuse_left _ _ _ _ _ _ q2618 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2648 := Oom.fuse_cancel _ _ _ _ _ _ q2647 (Oom.V t.h) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2649 := Oom.fuse_both _ _ _ _ _ _ q2648 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2650 := Oom.fuse_neg _ _ _ _ _ _ q2649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2646
     have q2651 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V t.h) (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (@Turn.high c f t)) q2650
     have q2652 := Oom.fuse_cancel _ _ _ _ _ _ q2624 (Oom.V t.h) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2653 := Oom.fuse_both _ _ _ _ _ _ q2652 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2654 := Oom.fuse_pos _ _ _ _ _ _ q2653 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2651)
     have q2655 := Oom.fuse_left _ _ _ _ _ _ q2618 (Oom.V t.h) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2656 := Oom.fuse_cancel _ _ _ _ _ _ q2655 (Oom.L (2 ^ t.h) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2657 := Oom.fuse_both _ _ _ _ _ _ q2656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2658 := Oom.fuse_neg _ _ _ _ _ _ q2657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2654
     have q2659 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ t.h)) (Oom.dot (Int.ofNat 1) (Oom.V t.h) Oom.dotZ))) :) _ q2622 q2658
     have q2660 := Oom.fuse_cancel _ _ _ _ _ _ q2624 (Oom.L (2 ^ t.h) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2661 := Oom.fuse_both _ _ _ _ _ _ q2660 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2662 := Oom.fuse_pos _ _ _ _ _ _ q2661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2659)
     have q2663 := Oom.fuse_neg _ _ _ _ _ _ q2621 rfl rfl rfl false false q2662
     have q2664 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Vec t.h))) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ t.h)) Oom.dotZ))) :) _ q2617 q2663
     have q2665 := Oom.fuse_cancel _ _ _ _ _ _ q2624 (Oom.L (Nat.card (Vec t.h))) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2666 := Oom.fuse_both _ _ _ _ _ _ q2665 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2667 := Oom.fuse_pos _ _ _ _ _ _ q2666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2664)
     have q2668 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (Press.lo c)))
     have q2669 := Oom.fuse_right _ _ _ _ _ _ q47 q217 (Int.negSucc 2019) (Int.ofNat 2020) rfl
     have q2670 := Oom.fuse_right _ _ _ _ _ _ q2669 q277 (Int.ofNat 10) (Int.negSucc 9) rfl
     let q2671 := Oom.L (2 ^ Press.lo c)
     have q2672 := Oom.fuse_left _ _ _ _ _ _ q2670 q2671 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2673 := Oom.fuse_cancel _ _ _ _ _ _ q2672 q2604 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2674 := Oom.fuse_both _ _ _ _ _ _ q2673 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2675 := Oom.fuse_cancel _ _ _ _ _ _ q53 q217 (Int.ofNat 2020) (Int.negSucc 2019) rfl
     have q2676 := Oom.fuse_cancel _ _ _ _ _ _ q2675 q277 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q2677 := Oom.fuse_cancel _ _ _ _ _ _ q2676 q2671 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2678 := Oom.fuse_both _ _ _ _ _ _ q2677 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2679 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ Press.lo c :))
     let q2681 := Oom.V (c.dH - Press.hi c - block c)
     let q2682 := Oom.V (c.dH - Press.hi c)
     have q2685 := fun (q2680 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2681 (Oom.dot (Int.negSucc 0) (Oom.V (block c)) (Oom.dot (Int.ofNat 1) q2682 Oom.dotZ))))) (q2683 : Oom.Miss false (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2681 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2681 _ _ _ (@Oom.Order.step _ _ q2682 _ _ _ rfl) rfl) q2680) q2683
     have q2686 := Oom.fuse_left _ _ _ _ _ _ q2670 q2682 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2687 := Oom.fuse_left _ _ _ _ _ _ q2686 (Oom.V (block c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2688 := Oom.fuse_cancel _ _ _ _ _ _ q2687 q2681 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2689 := Oom.fuse_both _ _ _ _ _ _ q2688 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2690 := Oom.fuse_both _ _ _ _ _ _ q53 q217 (Int.ofNat 2020) (Int.negSucc 1999) (Int.ofNat 20) rfl
     have q2691 := Oom.fuse_left _ _ _ _ _ _ q2690 q277 (Int.negSucc 9) (Int.negSucc 9) rfl
     have q2692 := Oom.fuse_left _ _ _ _ _ _ q2691 q2682 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2693 := Oom.fuse_cancel _ _ _ _ _ _ q2692 (Oom.V (block c)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2694 := Oom.fuse_both _ _ _ _ _ _ q2693 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2695 := Oom.fuse_cancel _ _ _ _ _ _ q53 q217 (Int.ofNat 20) (Int.negSucc 19) rfl
     have q2696 := Oom.fuse_cancel _ _ _ _ _ _ q2695 q277 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q2697 := Oom.fuse_cancel _ _ _ _ _ _ q2696 q2682 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2698 := Oom.fuse_both _ _ _ _ _ _ q2697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2702 := fun (q2699 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2682 (Oom.dot (Int.negSucc 0) q2631 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ))))) (q2700 : Oom.Miss false (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2682 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2682 _ _ _ (@Oom.Order.step _ _ _ q2631 _ _ rfl) rfl) q2699) q2700
     have q2703 := Oom.fuse_right _ _ _ _ _ _ q47 q217 (Int.negSucc 19) (Int.ofNat 20) rfl
     have q2704 := Oom.fuse_right _ _ _ _ _ _ q2703 q277 (Int.ofNat 10) (Int.negSucc 9) rfl
     have q2705 := Oom.fuse_left _ _ _ _ _ _ q2704 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2706 := Oom.fuse_left _ _ _ _ _ _ q2705 q2631 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2707 := Oom.fuse_cancel _ _ _ _ _ _ q2706 q2682 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2708 := Oom.fuse_both _ _ _ _ _ _ q2707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2709 := Oom.fuse_left _ _ _ _ _ _ q2695 q277 (Int.negSucc 9) (Int.negSucc 9) rfl
     have q2710 := Oom.fuse_left _ _ _ _ _ _ q2709 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2711 := Oom.fuse_cancel _ _ _ _ _ _ q2710 q2631 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2712 := Oom.fuse_both _ _ _ _ _ _ q2711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2713 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
     have q2714 := Oom.fuse_right _ _ _ _ _ _ q47 q277 (Int.ofNat 10) (Int.negSucc 9) rfl
     have q2715 := Oom.fuse_left _ _ _ _ _ _ q2714 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2716 := Oom.fuse_cancel _ _ _ _ _ _ q2715 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2717 := Oom.fuse_both _ _ _ _ _ _ q2716 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2718 := Oom.fuse_cancel _ _ _ _ _ _ q53 q277 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q2719 := Oom.fuse_cancel _ _ _ _ _ _ q2718 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2720 := Oom.fuse_both _ _ _ _ _ _ q2719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2721 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
     have q2722 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) q277 Oom.dotZ))) q2721
     have q2723 := Oom.fuse_pos _ _ _ _ _ _ q2720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2722
     have q2724 := Oom.fuse_neg _ _ _ _ _ _ q2717 rfl rfl rfl false false q2723
     have q2725 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) Oom.dotZ)))) _ q2713 q2724
     have q2726 := Oom.fuse_cancel _ _ _ _ _ _ q2718 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2727 := Oom.fuse_both _ _ _ _ _ _ q2726 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2728 := Oom.fuse_pos _ _ _ _ _ _ q2727 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2725)
     have q2730 := Oom.eq_le _ (Press.hi c) (@Eq.refl ℕ (20 * c.dp))
     have q2732 := fun (q2729 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2631 (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ q2730 (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q2631 _ _ rfl) q2729)
     have q2733 := Oom.fuse_left _ _ _ _ _ _ q2703 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2734 := Oom.fuse_cancel _ _ _ _ _ _ q2733 q2631 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2735 := Oom.fuse_both _ _ _ _ _ _ q2734 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2736 := Oom.fuse_cancel _ _ _ _ _ _ q2695 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2737 := Oom.fuse_both _ _ _ _ _ _ q2736 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2738 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
     have q2739 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (20 * c.dp)) (Oom.dot (Int.negSucc 19) q217 Oom.dotZ))) q2738
     have q2740 := Oom.fuse_pos _ _ _ _ _ _ q2737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2739
     have q2741 := Oom.fuse_neg _ _ _ _ _ _ q2735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2740
     have q2742 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2732 q2741)
     have q2743 := Oom.fuse_pos _ _ _ _ _ _ q2712 rfl rfl rfl true _ q2728 q2742
     have q2744 := Oom.fuse_neg _ _ _ _ _ _ q2708 rfl rfl rfl false false q2743
     have q2745 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
     have q2746 := Oom.fuse_right _ _ _ _ _ _ q2745 q217 (Int.negSucc 19) (Int.ofNat 2) rfl
     have q2747 := Oom.fuse_right _ _ _ _ _ _ q2746 q277 (Int.ofNat 10) (Int.negSucc 0) rfl
     have q2748 := Oom.fuse_cancel _ _ _ _ _ _ q2747 q2682 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2749 := Oom.fuse_both _ _ _ _ _ _ q2748 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2750 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
     have q2751 := Oom.fuse_both _ _ _ _ _ _ q2750 q217 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q2752 := Oom.fuse_cancel _ _ _ _ _ _ q2751 q277 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2753 := Oom.fuse_both _ _ _ _ _ _ q2752 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2754 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
     have q2755 := Oom.fuse_right _ _ _ _ _ _ q2754 q141 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q2756 := Oom.fuse_cancel _ _ _ _ _ _ q2755 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2757 := Oom.fuse_both _ _ _ _ _ _ q2756 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2758 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
     have q2759 := Oom.fuse_right _ _ _ _ _ _ q2758 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
     have q2760 := Oom.fuse_cancel _ _ _ _ _ _ q2759 q141 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2761 := Oom.fuse_both _ _ _ _ _ _ q2760 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2762 := Oom.fuse_right _ _ _ _ _ _ q2758 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
     have q2763 := Oom.fuse_cancel _ _ _ _ _ _ q2762 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2764 := Oom.fuse_both _ _ _ _ _ _ q2763 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2765 := Oom.fuse_cancel _ _ _ _ _ _ q2754 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2766 := Oom.fuse_both _ _ _ _ _ _ q2765 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q2767 := Oom.fuse_pos _ _ _ _ _ _ q2766 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2768 := Oom.fuse_pos _ _ _ _ _ _ q2764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2767 q772
     have q2769 := Oom.fuse_pos _ _ _ _ _ _ q2761 rfl rfl rfl true _ q2768 q774
     have q2770 := Oom.fuse_pos _ _ _ _ _ _ q2757 rfl rfl rfl true _ q2769 q776
     have q2771 := Oom.fuse_pos _ _ _ _ _ _ q2753 rfl rfl rfl true _ q2770 q778
     have q2772 := Oom.fuse_neg _ _ _ _ _ _ q2749 rfl rfl rfl false false q2771
     have q2773 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2702 q2744 q2772)
     have q2774 := Oom.fuse_pos _ _ _ _ _ _ q2698 rfl rfl rfl true _ Oom.miss_zero q2773
     have q2776 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
     have q2778 := fun (q2775 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (block c)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 2000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ q2776
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2775)
     have q2779 := Oom.fuse_cancel _ _ _ _ _ _ q2581 (Oom.V (shield 2000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2780 := Oom.fuse_both _ _ _ _ _ _ q2779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2781 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
     have q2782 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 2000 * c.dp)) (Oom.dot (Int.negSucc 1999) q217 Oom.dotZ))) q2781
     have q2783 := Oom.fuse_pos _ _ _ _ _ _ q2780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2782
     have q2784 := Oom.fuse_left _ _ _ _ _ _ q2575 (Oom.V (shield 2000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2785 := Oom.fuse_cancel _ _ _ _ _ _ q2784 (Oom.V (block c)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2786 := Oom.fuse_both _ _ _ _ _ _ q2785 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2787 := Oom.fuse_neg _ _ _ _ _ _ q2786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2783
     have q2788 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2778 q2787)
     have q2789 := Oom.fuse_pos _ _ _ _ _ _ q2694 rfl rfl rfl true _ q2774 q2788
     have q2790 := Oom.fuse_neg _ _ _ _ _ _ q2689 rfl rfl rfl false false q2789
     have q2791 := Oom.fuse_right _ _ _ _ _ _ q2745 q217 (Int.negSucc 2019) (Int.ofNat 202) rfl
     have q2792 := Oom.fuse_right _ _ _ _ _ _ q2791 q277 (Int.ofNat 10) (Int.negSucc 0) rfl
     have q2793 := Oom.fuse_cancel _ _ _ _ _ _ q2792 q2681 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2794 := Oom.fuse_both _ _ _ _ _ _ q2793 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2795 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
     have q2796 := Oom.fuse_both _ _ _ _ _ _ q2795 q217 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q2797 := Oom.fuse_cancel _ _ _ _ _ _ q2796 q277 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2798 := Oom.fuse_both _ _ _ _ _ _ q2797 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2799 := Oom.fuse_pos _ _ _ _ _ _ q2798 rfl rfl rfl true _ q2770 q778
     have q2800 := Oom.fuse_neg _ _ _ _ _ _ q2794 rfl rfl rfl false false q2799
     have q2801 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2685 q2790 q2800)
     have q2802 := Oom.fuse_cancel _ _ _ _ _ _ q2676 q2681 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2803 := Oom.fuse_both _ _ _ _ _ _ q2802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2804 := Oom.fuse_pos _ _ _ _ _ _ q2803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2801
     have q2805 := Oom.fuse_left _ _ _ _ _ _ q2670 q2681 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2806 := Oom.fuse_cancel _ _ _ _ _ _ q2805 (Oom.V (Press.lo c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2807 := Oom.fuse_both _ _ _ _ _ _ q2806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2808 := Oom.fuse_neg _ _ _ _ _ _ q2807 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2804
     have q2809 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (Press.lo c)) (Oom.dot (Int.ofNat 1) q2681 Oom.dotZ)))) _ (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)) q2808
     have q2810 := Oom.fuse_cancel _ _ _ _ _ _ q2676 (Oom.V (Press.lo c)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2811 := Oom.fuse_both _ _ _ _ _ _ q2810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2812 := Oom.fuse_pos _ _ _ _ _ _ q2811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2809)
     have q2813 := Oom.fuse_left _ _ _ _ _ _ q2670 (Oom.V (Press.lo c)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2814 := Oom.fuse_cancel _ _ _ _ _ _ q2813 q2671 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2815 := Oom.fuse_both _ _ _ _ _ _ q2814 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2816 := Oom.fuse_neg _ _ _ _ _ _ q2815 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2812
     have q2817 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2671 (Oom.dot (Int.ofNat 1) (Oom.V (Press.lo c)) Oom.dotZ)))) _ q2679 q2816
     have q2818 := Oom.fuse_pos _ _ _ _ _ _ q2678 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2817)
     have q2819 := Oom.fuse_neg _ _ _ _ _ _ q2674 rfl rfl rfl false false q2818
     have q2820 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2604 (Oom.dot (Int.ofNat 1) q2671 Oom.dotZ)))) _ q2668 q2819
     have q2821 := Oom.fuse_pos _ _ _ _ _ _ q2616 rfl rfl rfl true _ q2667 (Oom.FM.Forward.toHolds _ _ q2820)
     have q2822 := Oom.fuse_neg _ _ _ _ _ _ q2611 rfl rfl rfl false false q2821
     have q2823 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
     have q2824 := Oom.fuse_both _ _ _ _ _ _ q2823 q217 (Int.ofNat 2000) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997999) rfl
     have q2825 := Oom.fuse_cancel _ _ _ _ _ _ q2824 q277 (Int.negSucc 9) (Int.ofNat 1) rfl
     have q2826 := Oom.fuse_both _ _ _ _ _ _ q2825 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2827 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000) (Int.ofNat 1)
     have q2828 := Oom.fuse_right _ _ _ _ _ _ q2827 q141 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997999999999999999999999) rfl
     have q2829 := Oom.fuse_cancel _ _ _ _ _ _ q2828 q217 (Int.negSucc 9999999999999997999) (Int.ofNat 1) rfl
     have q2830 := Oom.fuse_both _ _ _ _ _ _ q2829 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2831 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000000000000000000000) (Int.ofNat 1)
     have q2832 := Oom.fuse_right _ _ _ _ _ _ q2831 q59 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999) rfl
     have q2833 := Oom.fuse_cancel _ _ _ _ _ _ q2832 q141 (Int.negSucc 9999999999999997999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2834 := Oom.fuse_both _ _ _ _ _ _ q2833 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2835 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
     have q2836 := @Eq.refl ℤ (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     have q2837 := Oom.fuse_right _ _ _ _ _ _ q2835 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2836
     have q2838 := Oom.fuse_cancel _ _ _ _ _ _ q2837 q59 (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2839 := Oom.fuse_both _ _ _ _ _ _ q2838 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2840 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q2841 := Oom.fuse_cancel _ _ _ _ _ _ q2840 q10 (Int.negSucc 9999999999999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2842 := @Eq.refl ℤ (Int.negSucc 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q2843 := Oom.fuse_both _ _ _ _ _ _ q2841 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2842
     have q2844 := Oom.fuse_pos _ _ _ _ _ _ q2843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2845 := Oom.fuse_pos _ _ _ _ _ _ q2839 rfl rfl rfl true _ q2844 q772
     have q2846 := Oom.fuse_pos _ _ _ _ _ _ q2834 rfl rfl rfl true _ q2845 q774
     have q2847 := Oom.fuse_pos _ _ _ _ _ _ q2830 rfl rfl rfl true _ q2846 q776
     have q2848 := Oom.fuse_pos _ _ _ _ _ _ q2826 rfl rfl rfl true _ q2847 q778
     have q2849 := Oom.fuse_cancel _ _ _ _ _ _ q2576 q2603 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2850 := Oom.fuse_both _ _ _ _ _ _ q2849 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2851 := Oom.fuse_neg _ _ _ _ _ _ q2850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2848
     have q2852 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2607 q2822 q2851)
     have q2853 := Oom.fuse_cancel _ _ _ _ _ _ q2582 q2603 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2854 := Oom.fuse_both _ _ _ _ _ _ q2853 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2855 := Oom.fuse_pos _ _ _ _ _ _ q2854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2852
     have q2856 := Oom.fuse_left _ _ _ _ _ _ q2576 q2603 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2857 := Oom.fuse_cancel _ _ _ _ _ _ q2856 q2588 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2858 := Oom.fuse_both _ _ _ _ _ _ q2857 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2859 := Oom.fuse_neg _ _ _ _ _ _ q2858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2855
     have q2860 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2588 (Oom.dot (Int.ofNat 1) q2603 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Nat.card_prod _ _))) q2859
     have q2861 := Oom.fuse_cancel _ _ _ _ _ _ q2582 q2588 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2862 := Oom.fuse_both _ _ _ _ _ _ q2861 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2863 := Oom.fuse_pos _ _ _ _ _ _ q2862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2860)
     have q2864 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector t.k))
     have q2865 := Oom.fuse_right _ _ _ _ _ _ q47 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2866 := Oom.fuse_left _ _ _ _ _ _ q2865 (Oom.L (2 ^ t.k) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2867 := Oom.fuse_cancel _ _ _ _ _ _ q2866 q2587 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2868 := Oom.fuse_both _ _ _ _ _ _ q2867 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2869 := Oom.fuse_cancel _ _ _ _ _ _ q53 q442 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2870 := Oom.fuse_cancel _ _ _ _ _ _ q2869 (Oom.L t.τ) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2871 := Oom.fuse_both _ _ _ _ _ _ q2870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2872 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t.τ) (Oom.dot (Int.ofNat 1) q442 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@Turn.small c f t))
     have q2873 := Oom.fuse_pos _ _ _ _ _ _ q2871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2872
     have q2874 := Oom.fuse_left _ _ _ _ _ _ q2865 (Oom.L t.τ) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2875 := Oom.fuse_cancel _ _ _ _ _ _ q2874 (Oom.L (2 ^ t.k) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2876 := Oom.fuse_both _ _ _ _ _ _ q2875 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2877 := Oom.fuse_neg _ _ _ _ _ _ q2876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2873
     have q2878 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ t.k)) (Oom.dot (Int.ofNat 1) (Oom.L t.τ) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (@Turn.pack c f t)) q2877
     have q2879 := Oom.fuse_cancel _ _ _ _ _ _ q2869 (Oom.L (2 ^ t.k) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2880 := Oom.fuse_both _ _ _ _ _ _ q2879 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q2881 := Oom.fuse_pos _ _ _ _ _ _ q2880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2878)
     have q2882 := Oom.fuse_neg _ _ _ _ _ _ q2868 rfl rfl rfl false false q2881
     have q2883 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2587 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ t.k)) Oom.dotZ))) :) _ q2864 q2882
     have q2884 := Oom.fuse_pos _ _ _ _ _ _ q2601 rfl rfl rfl true _ q2863 (Oom.FM.Forward.toHolds _ _ q2883)
     have q2885 := Oom.fuse_neg _ _ _ _ _ _ q2595 rfl rfl rfl false false q2884
     have q2886 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
     have q2887 := Oom.fuse_left _ _ _ _ _ _ q2886 q217 (Int.ofNat 2000) (Int.ofNat 200) rfl
     have q2888 := Oom.fuse_left _ _ _ _ _ _ q2887 q277 (Int.negSucc 9) (Int.negSucc 0) rfl
     have q2889 := Oom.fuse_cancel _ _ _ _ _ _ q2888 q383 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2890 := Oom.fuse_both _ _ _ _ _ _ q2889 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q2891 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999800)
     have q2892 := Oom.fuse_both _ _ _ _ _ _ q2891 q217 (Int.ofNat 200) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q2893 := Oom.fuse_cancel _ _ _ _ _ _ q2892 q277 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2894 := Oom.fuse_both _ _ _ _ _ _ q2893 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2895 := Oom.fuse_pos _ _ _ _ _ _ q2894 rfl rfl rfl true _ q2770 q778
     have q2896 := Oom.fuse_pos _ _ _ _ _ _ q2890 rfl rfl rfl true _ q2895 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q4))
     have q2897 := Oom.fuse_right _ _ _ _ _ _ q2597 q383 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2898 := Oom.fuse_cancel _ _ _ _ _ _ q2897 (Oom.L τ) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2899 := Oom.fuse_both _ _ _ _ _ _ q2898 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2900 := Oom.fuse_pos _ _ _ _ _ _ q2899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2896 (Oom.FM.Forward.toHolds _ _ q440)
     have q2901 := Oom.fuse_right _ _ _ _ _ _ q2597 (Oom.L τ) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2902 := Oom.fuse_cancel _ _ _ _ _ _ q2901 q442 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2903 := Oom.fuse_both _ _ _ _ _ _ q2902 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2904 := Oom.fuse_pos _ _ _ _ _ _ q2903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2900 (Oom.FM.Forward.toHolds _ _ q458)
     have q2905 := Oom.fuse_cancel _ _ _ _ _ _ q2577 q2574 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2906 := Oom.fuse_both _ _ _ _ _ _ q2905 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2907 := Oom.fuse_neg _ _ _ _ _ _ q2906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2904
     have q2908 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2591 q2885 q2907)
     have q2909 := Oom.fuse_pos _ _ _ _ _ _ q2585 rfl rfl rfl true _ Oom.miss_zero q2908
     have q2910 := Oom.fuse_neg _ _ _ _ _ _ q2580 rfl rfl rfl false false q2909
     have q2911 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2053 (Oom.dot (Int.ofNat 1) q2574 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2051 _ (@Oom.eq_le q2051 _ (@Nat.card_prod _ _))) q2910
     have q2912 := Oom.fuse_pos _ _ _ _ _ _ q2072 rfl rfl rfl true _ q2573 (Oom.FM.Forward.toHolds _ _ q2911)
     have q2913 := Oom.fuse_neg _ _ _ _ _ _ q2061 rfl rfl rfl false false q2912
     have q2914 := Oom.fuse_left _ _ _ _ _ _ q2390 q217 (Int.ofNat 2000) (Int.ofNat 2000) rfl
     have q2915 := Oom.fuse_left _ _ _ _ _ _ q2914 q312 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2916 := Oom.fuse_left _ _ _ _ _ _ q2915 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2917 := Oom.fuse_left _ _ _ _ _ _ q2916 q442 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2918 := Oom.fuse_left _ _ _ _ _ _ q2917 q1617 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2919 := Oom.fuse_cancel _ _ _ _ _ _ q2918 q555 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2920 := Oom.fuse_both _ _ _ _ _ _ q2919 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
     have q2921 := Oom.fuse_left _ _ _ _ _ _ q2395 q217 (Int.ofNat 2000) (Int.ofNat 2000) rfl
     have q2922 := Oom.fuse_left _ _ _ _ _ _ q2921 q312 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2923 := Oom.fuse_left _ _ _ _ _ _ q2922 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2924 := Oom.fuse_left _ _ _ _ _ _ q2923 q442 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2925 := Oom.fuse_cancel _ _ _ _ _ _ q2924 q1617 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2926 := Oom.fuse_both _ _ _ _ _ _ q2925 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
     have q2927 := Oom.fuse_left _ _ _ _ _ _ q322 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 3999999999999999999) rfl
     have q2928 := Oom.fuse_left _ _ _ _ _ _ q2927 q141 (Int.negSucc 395) (Int.negSucc 395) rfl
     have q2929 := Oom.fuse_left _ _ _ _ _ _ q2928 q217 (Int.ofNat 2000) (Int.ofNat 2000) (@Eq.refl ℤ (Int.ofNat 2000))
     have q2930 := Oom.fuse_right _ _ _ _ _ _ q2929 q277 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) q1835
     have q2931 := Oom.fuse_cancel _ _ _ _ _ _ q2930 q312 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
     have q2932 := Oom.fuse_both _ _ _ _ _ _ q2931 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 58) rfl
     have q2933 := Oom.fuse_left _ _ _ _ _ _ q288 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 3999999999999999999) rfl
     have q2934 := Oom.fuse_left _ _ _ _ _ _ q2933 q141 (Int.negSucc 395) (Int.negSucc 395) rfl
     have q2935 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999997999)
     have q2936 := Oom.fuse_both _ _ _ _ _ _ q2934 q217 (Int.ofNat 2000) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999997999) q2935
     have q2937 := Oom.fuse_cancel _ _ _ _ _ _ q2936 q277 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2938 := Oom.fuse_both _ _ _ _ _ _ q2937 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 58) rfl
     have q2939 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999998000) (Int.ofNat 1)
     have q2940 := Oom.fuse_left _ _ _ _ _ _ q2939 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 3999999999999999999) (@Eq.refl ℤ (Int.negSucc 3999999999999999999))
     have q2941 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000395)
     have q2942 := Oom.fuse_both _ _ _ _ _ _ q2940 q141 (Int.negSucc 395) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000395) q2941
     have q2943 := Oom.fuse_cancel _ _ _ _ _ _ q2942 q217 (Int.negSucc 1000000000000000000999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2944 := Oom.fuse_both _ _ _ _ _ _ q2943 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 58) rfl
     have q2945 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999998000000000000000000396) (Int.ofNat 1)
     have q2946 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000003999999999999999999)
     have q2947 := Oom.fuse_both _ _ _ _ _ _ q2945 q59 (Int.negSucc 3999999999999999999) (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000003999999999999999999) q2946
     have q2948 := Oom.fuse_cancel _ _ _ _ _ _ q2947 q141 (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000395) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2949 := Oom.fuse_both _ _ _ _ _ _ q2948 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 58) (@Eq.refl ℤ (Int.negSucc 58))
     have q2950 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000004000000000000000000) (Int.ofNat 1)
     have q2951 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000003999999999999999999999999999999999999999999999999999999)
     have q2952 := Oom.fuse_right _ _ _ _ _ _ q2950 q10 (Int.negSucc 999999999999999999999999999999999999)
       (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000003999999999999999999999999999999999999999999999999999999) q2951
     have q2953 := Oom.fuse_cancel _ _ _ _ _ _ q2952 q59 (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000003999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2954 := Oom.fuse_both _ _ _ _ _ _ q2953 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 58) (@Eq.refl ℤ (Int.negSucc 58))
     have q2955 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000004000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000004000000000000000000000000000000000000000000000000000000000000000000000059)
     have q2956 := Oom.fuse_cancel _ _ _ _ _ _ q2955 q10 (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000003999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
       (@Eq.refl ℤ (Int.ofNat 0))
     have q2957 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999998000000000000000000396000000000000000004000000000000000000000000000000000000000000000000000000000000000000000058)
     have q2958 := Oom.fuse_both _ _ _ _ _ _ q2956 Oom.dotU (Int.negSucc 58) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2957
     have q2959 := Oom.fuse_pos _ _ _ _ _ _ q2958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q766
     have q2960 := Oom.fuse_pos _ _ _ _ _ _ q2954 rfl rfl rfl true _ q2959 q772
     have q2961 := Oom.fuse_pos _ _ _ _ _ _ q2949 rfl rfl rfl true _ q2960 q774
     have q2962 := Oom.fuse_pos _ _ _ _ _ _ q2944 rfl rfl rfl true _ q2961 q776
     have q2963 := Oom.fuse_pos _ _ _ _ _ _ q2938 rfl rfl rfl true _ q2962 q778
     have q2964 := Oom.fuse_pos _ _ _ _ _ _ q2932 rfl rfl rfl true _ q2963 q780
     have q2965 := Oom.fuse_both _ _ _ _ _ _ q2921 q312 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
     have q2966 := Oom.fuse_cancel _ _ _ _ _ _ q2965 q347 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2967 := Oom.fuse_both _ _ _ _ _ _ q2966 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 58) (@Eq.refl ℤ (Int.negSucc 58))
     have q2968 := Oom.fuse_pos _ _ _ _ _ _ q2967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2964 q782
     have q2969 := Oom.fuse_cancel _ _ _ _ _ _ q2923 q383 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q2970 := Oom.fuse_both _ _ _ _ _ _ q2969 Oom.dotU (Int.negSucc 59) (Int.ofNat 1) (Int.negSucc 58) (@Eq.refl ℤ (Int.negSucc 58))
     have q2971 := Oom.fuse_pos _ _ _ _ _ _ q2970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2968 (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q4))
     have q2972 := Oom.fuse_right _ _ _ _ _ _ q2923 q383 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2973 := Oom.fuse_cancel _ _ _ _ _ _ q2972 (Oom.L τ) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2974 := Oom.fuse_both _ _ _ _ _ _ q2973 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2975 := Oom.fuse_pos _ _ _ _ _ _ q2974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2971 (Oom.FM.Forward.toHolds _ _ q440)
     have q2976 := Oom.fuse_right _ _ _ _ _ _ q2923 (Oom.L τ) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2977 := Oom.fuse_cancel _ _ _ _ _ _ q2976 q442 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q2978 := Oom.fuse_both _ _ _ _ _ _ q2977 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
     have q2979 := Oom.fuse_pos _ _ _ _ _ _ q2978 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2975 (Oom.FM.Forward.toHolds _ _ q458)
     have q2980 := Oom.fuse_pos _ _ _ _ _ _ q2926 rfl rfl rfl true _ q2979 q2558
     have q2981 := Oom.fuse_pos _ _ _ _ _ _ q2920 rfl rfl rfl true _ q2980 q899
     have q2982 := Oom.fuse_cancel _ _ _ _ _ _ q2036 q2052 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q2983 := Oom.fuse_both _ _ _ _ _ _ q2982 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q2984 := Oom.fuse_neg _ _ _ _ _ _ q2983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2981
     have q2985 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2057 q2913 q2984)
     have q2986 := Oom.fuse_cancel _ _ _ _ _ _ q2047 q2052 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q2987 := Oom.fuse_both _ _ _ _ _ _ q2986 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2988 := Oom.fuse_pos _ _ _ _ _ _ q2987 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2985
     have q2989 := Oom.fuse_left _ _ _ _ _ _ q2036 q2052 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q2990 := Oom.fuse_cancel _ _ _ _ _ _ q2989 q2037 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2991 := Oom.fuse_both _ _ _ _ _ _ q2990 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q2992 := Oom.fuse_neg _ _ _ _ _ _ q2991 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2988
     have q2993 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2037 (Oom.dot (Int.ofNat 1) q2052 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Nat.card_prod _ _))) q2992
     have q2994 := Oom.fuse_pos _ _ _ _ _ _ q2049 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2993)
     have q2995 := Oom.fuse_neg _ _ _ _ _ _ q2040 rfl rfl rfl false false q2994
     have q2996 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2007 (Oom.dot (Int.ofNat 1) q2037 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _ (@Oom.eq_le q6 _ (@Oom.fcard _ _))) q2995
     let q2998 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1203 q577)
     have q3006 := Oom.fuse_right _ _ _ _ _ _ q1983 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q3007 := Oom.fuse_left _ _ _ _ _ _ q3006 q1189 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3008 := Oom.fuse_left _ _ _ _ _ _ q3007 q2007 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3009 := Oom.fuse_cancel _ _ _ _ _ _ q3008 q1203 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q3010 := Oom.fuse_both _ _ _ _ _ _ q3009 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
     have q3012 := Oom.fuse_cancel _ _ _ _ _ _ q3006 q1203 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3013 := Oom.fuse_both _ _ _ _ _ _ q3012 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
     have q3016 := fun (q2997 : Oom.Miss true q1748 → Oom.Miss true q2998 → False) (q2999 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1203 (Oom.dot (Int.ofNat 1) q2007 q1192))) → Oom.Miss false q1204 → False)
       (q3000 : Oom.Miss true q1748) (q3001 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2007 (Oom.dot (Int.ofNat 1) q1189 q577)))) (q3002 : Oom.Miss true q1708) => have q3004 := (fun
       (q3003 : Oom.Miss true q2998) => q2997 q3000 q3003 :); have q3015 := (fun (q3005 : Oom.Holds true q2998) => have q3011 := (Oom.fuse_pos _ _ _ _ _ _ q3010 rfl rfl rfl false _ q3001 q3005 :);
       have q3014 := (Oom.fuse_pos _ _ _ _ _ _ q3013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3002 q3005 :); (q2999 q3011 q3014 :) :); (Oom.pivot _ _ q3004 q3015 :)
     have q3023 := Oom.fuse_left _ _ _ _ _ _ q3006 q1170 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3024 := Oom.fuse_cancel _ _ _ _ _ _ q3023 q1216 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3025 := Oom.fuse_both _ _ _ _ _ _ q3024 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
     have q3027 := Oom.fuse_left _ _ _ _ _ _ q3006 q1203 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3028 := Oom.fuse_cancel _ _ _ _ _ _ q3027 q1216 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3029 := Oom.fuse_both _ _ _ _ _ _ q3028 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
     have q3033 := fun (q3017 : Oom.Miss true q1219 → False) (q3018 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1216 (Oom.dot (Int.ofNat 1) q1170 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
       (Oom.dot (Int.negSucc 0) q1216 (Oom.dot (Int.ofNat 1) q1203 Oom.dotZ))) → False) (q3019 : Oom.Miss true q1748) (q3020 : Oom.Miss true q2998) => have q3031 := (fun (q3022 : Oom.Holds true q1219) =>
       have q3026 := (Oom.fuse_pos _ _ _ _ _ _ q3025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3019 q3022 :); have q3030 := (Oom.fuse_pos _ _ _ _ _ _ q3029 (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) false _ q3020 q3022 :); (q3018 q3026 q3030 :) :); (Oom.pivot _ _ (fun (q3021 : Oom.Miss true q1219) => q3017 q3021) q3031 :)
     have q3034 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
     have q3039 := fun (q3036 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1203 (Oom.dot (Int.ofNat 1) q2007 q1192)))) (q3037 : Oom.Miss false q1204) => And.left (@Oom.Laws.L_mulRow_up _ q6 q7 rfl)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1203 _ _ _ (@Oom.Order.step _ _ q1189 q2007 _ q1192 rfl) rfl) q3036) q3037
     have q3044 := fun (q3041 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1189 (Oom.dot (Int.ofNat 1) q1945 q473)))) (q3042 : Oom.Miss false q1190) => And.left q1201 (@Oom.Order.restore _ _ _ _
       (@Oom.Order.ins _ q1189 _ _ _ (@Oom.Order.step _ _ q383 q1945 _ q473 rfl) rfl) q3041) q3042
     let q3050 := Oom.L (τ ^ shield 100 * f.progress)
     let q3051 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3050 (Oom.dot (Int.negSucc 0) q1617 q1544))
     have q3059 := Oom.fuse_right _ _ _ _ _ _ q1491 q1541 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q3060 := Oom.fuse_right _ _ _ _ _ _ q3059 q1617 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q3061 := Oom.fuse_cancel _ _ _ _ _ _ q3060 q3050 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q3062 := Oom.fuse_both _ _ _ _ _ _ q3061 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q3065 := fun (q3049 : Oom.Miss false q3051 → Oom.Miss false q1545 → Oom.Miss false q1622 → False) (q3052 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3050 q1449)) → False)
       (q3053 : Oom.Miss false q1545) (q3054 : Oom.Miss false q1622) (q3055 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1617 (Oom.dot (Int.negSucc 0) q1541 q1449)))) => have q3057 := (fun
       (q3056 : Oom.Miss false q3051) => q3049 q3056 q3053 q3054 :); have q3064 := (fun (q3058 : Oom.Holds false q3051) => have q3063 := (Oom.fuse_pos _ _ _ _ _ _ q3062 rfl rfl rfl false _ q3055 q3058 :); (q3052 q3063 :) :);
       (Oom.pivot _ _ q3057 q3064 :)
     have q3070 := fun (q3066 : Oom.Miss false q3051) (q3067 : Oom.Miss false q1545) (q3068 : Oom.Miss false q1622) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3050 _ _ _
       (@Oom.Order.step _ _ q1541 q1617 _ q1544 rfl) rfl) q3066) q3067 q3068
     let q3072 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q515 (Oom.dot (Int.negSucc 0) q3050 Oom.dotZ))
     have q3078 := Oom.fuse_right _ _ _ _ _ _ q1491 q3050 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q3079 := Oom.fuse_cancel _ _ _ _ _ _ q3078 q515 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3080 := Oom.fuse_both _ _ _ _ _ _ q3079 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q3083 := fun (q3071 : Oom.Miss false q3072 → False) (q3073 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q515 q1449)) → False) (q3074 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q3050 q1449))) => have q3076 := (fun (q3075 : Oom.Miss false q3072) => q3071 q3075 :); have q3082 := (fun (q3077 : Oom.Holds false q3072) => have q3081 := (Oom.fuse_pos _ _ _ _ _ _ q3080 (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3074 q3077 :); (q3073 q3081 :) :); (Oom.pivot _ _ q3076 q3082 :)
     have q3086 := fun (q3084 : Oom.Miss false q3072) => Oom.Laws.L_leRow _ _ room (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q3050 q515 _ _ rfl) q3084)
     have q3087 := Oom.combine _ _ _ q3065 q3070 (Oom.combine _ _ _ q3083 q3086 q1513)
     let q3092 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1541 (Oom.dot (Int.ofNat 1) (Oom.L tax) q1390))
     have q3104 := Oom.fuse_left _ _ _ _ _ _ q1564 (Oom.L tax) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3105 := Oom.fuse_cancel _ _ _ _ _ _ q3104 q1541 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3106 := Oom.fuse_both _ _ _ _ _ _ q3105 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
     have q3109 := fun (q3090 : Oom.Miss false q1542 → False) (q3091 : Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q1517 → Oom.Miss false q1545 → Oom.Miss true q1453 → Oom.Miss true q3092 → Oom.Miss true q1518 → False)
       (q3093 : Oom.Miss true q386) (q3094 : Oom.Miss true q1431) (q3095 : Oom.Miss true q1517) (q3096 : Oom.Miss false q1351) (q3097 : Oom.Miss true q1453) (q3098 : Oom.Miss true q1454) (q3099 : Oom.Miss true q1518) => have q3101 := (fun
       (q3100 : Oom.Miss false q1542) => q3090 q3100 :); have q3108 := (fun (q3102 : Oom.Holds false q1542) => have q3103 := (Oom.fuse_pos _ _ _ _ _ _ q1559 rfl rfl rfl false _ q3096 q3102 :); have q3107 := (Oom.fuse_pos _ _ _ _ _ _ q3106
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3098 q3102 :); (q3091 q3093 q3094 q3095 q3103 q3097 q3107 q3099 :) :); (Oom.pivot _ _ q3101 q3108 :)
     let q3111 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q1484)
     have q3123 := Oom.fuse_right _ _ _ _ _ _ q53 (Oom.L tax) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q3124 := Oom.fuse_cancel _ _ _ _ _ _ q3123 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3125 := Oom.fuse_both _ _ _ _ _ _ q3124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q3128 := fun (q3110 : Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q1517 → Oom.Miss true q3111 → Oom.Miss false q1545 → Oom.Miss true q1453 → Oom.Miss true q3092 → False) (q3112 : Oom.Miss false (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q3113 : Oom.Miss true q386) (q3114 : Oom.Miss true q1431) (q3115 : Oom.Miss true q1517) (q3116 : Oom.Miss false q1545) (q3117 : Oom.Miss true q1453)
       (q3118 : Oom.Miss true q3092) (q3119 : Oom.Miss true q1518) => have q3121 := (fun (q3120 : Oom.Miss true q3111) => q3110 q3113 q3114 q3115 q3120 q3116 q3117 q3118 :); have q3127 := (fun (q3122 : Oom.Holds true q3111) =>
       have q3126 := (Oom.fuse_pos _ _ _ _ _ _ q3125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3119 q3122 :); (q3112 q3126 :) :); (Oom.pivot _ _ q3121 q3127 :)
     let q3130 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1617 q1452)
     let q3131 := Oom.dot (Int.ofNat 3) Oom.dotU q1618
     have q3141 := Oom.fuse_right _ _ _ _ _ _ q1635 (Oom.L tax) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q3142 := Oom.fuse_cancel _ _ _ _ _ _ q3141 q1617 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q3143 := Oom.fuse_both _ _ _ _ _ _ q3142 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have q3145 := Oom.fuse_cancel _ _ _ _ _ _ q1633 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3146 := Oom.fuse_cancel _ _ _ _ _ _ q3145 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3147 := Oom.fuse_right _ _ _ _ _ _ q3146 (Oom.L tax) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q3148 := Oom.fuse_left _ _ _ _ _ _ q3147 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3149 := Oom.fuse_cancel _ _ _ _ _ _ q3148 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3150 := Oom.fuse_both _ _ _ _ _ _ q3149 Oom.dotU (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) rfl
     have q3154 := Oom.fuse_right _ _ _ _ _ _ q1646 (Oom.L tax) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3155 := Oom.fuse_cancel _ _ _ _ _ _ q3154 q1617 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3156 := Oom.fuse_both _ _ _ _ _ _ q3155 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
     have q3158 := Oom.fuse_right _ _ _ _ _ _ q1653 (Oom.L tax) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3159 := Oom.fuse_left _ _ _ _ _ _ q3158 q1541 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q3160 := Oom.fuse_cancel _ _ _ _ _ _ q3159 q1617 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q3161 := Oom.fuse_both _ _ _ _ _ _ q3160 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
     have q3164 := fun (q3129 : Oom.Miss true q386 → Oom.Miss true q1431 → Oom.Miss true q1620 → Oom.Miss true q3130 → Oom.Miss true q3131 → False) (q3132 : Oom.Miss false q1545 → Oom.Miss false q1622 → Oom.Miss false (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1617 (Oom.dot (Int.negSucc 0) q1541 q1449))) → False) (q3133 : Oom.Miss true q386) (q3134 : Oom.Miss true q1431) (q3135 : Oom.Miss true q1517) (q3136 : Oom.Miss true q3111)
       (q3137 : Oom.Miss false q1545) (q3138 : Oom.Miss true q1453) (q3139 : Oom.Miss true q3092) => have q3152 := (fun (q3140 : Oom.Miss true q3130) => have q3144 := (Oom.fuse_neg _ _ _ _ _ _ q3143 (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) true _ q3135 q3140 :); have q3151 := (Oom.fuse_neg _ _ _ _ _ _ q3150 rfl rfl rfl true _ q3136 q3140 :); (q3129 q3133 q3134 q3144 q3140 q3151 :) :); have q3163 := (fun (q3153 : Oom.Holds true q3130) =>
       have q3157 := (Oom.fuse_pos _ _ _ _ _ _ q3156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3138 q3153 :); have q3162 := (Oom.fuse_pos _ _ _ _ _ _ q3161 rfl rfl rfl false _ q3139 q3153 :);
       (q3132 q3137 q3157 q3162 :) :); (Oom.pivot _ _ q3152 q3163 :)
     have q3177 := fun (q3165 : Oom.Miss false q516 → False) (q3166 : Oom.Miss true q386 → Oom.Miss true q1663 → Oom.Miss true q1620 → Oom.Miss true q3130 → Oom.Miss true q3131 → False) (q3167 : Oom.Miss true q386)
       (q3168 : Oom.Miss true q1431) (q3169 : Oom.Miss true q1620) (q3170 : Oom.Miss true q3130) (q3171 : Oom.Miss true q3131) => have q3175 := (fun (q3173 : Oom.Holds false q516) =>
       have q3174 := (Oom.fuse_pos _ _ _ _ _ _ q1671 rfl rfl rfl true _ q3168 q3173 :); (q3166 q3167 q3174 q3169 q3170 q3171 :) :); (Oom.pivot _ _ (fun (q3172 : Oom.Miss false q516) => q3165 q3172) q3175 :)
     have q3190 := fun (q3178 : Oom.Miss false q537 → False) (q3179 : Oom.Miss true q386 → Oom.Miss true q1678 → Oom.Miss true q1620 → Oom.Miss true q3130 → Oom.Miss true q3131 → False) (q3180 : Oom.Miss true q386)
       (q3181 : Oom.Miss true q1663) (q3182 : Oom.Miss true q1620) (q3183 : Oom.Miss true q3130) (q3184 : Oom.Miss true q3131) => have q3188 := (fun (q3186 : Oom.Holds false q537) =>
       have q3187 := (Oom.fuse_pos _ _ _ _ _ _ q1686 rfl rfl rfl true _ q3181 q3186 :); (q3179 q3180 q3187 q3182 q3183 q3184 :) :); (Oom.pivot _ _ (fun (q3185 : Oom.Miss false q537) => q3178 q3185) q3188 :)
     have q3203 := fun (q3191 : Oom.Miss false q556 → False) (q3192 : Oom.Miss true q386 → Oom.Miss true q1693 → Oom.Miss true q1620 → Oom.Miss true q3130 → Oom.Miss true q3131 → False) (q3193 : Oom.Miss true q386)
       (q3194 : Oom.Miss true q1678) (q3195 : Oom.Miss true q1620) (q3196 : Oom.Miss true q3130) (q3197 : Oom.Miss true q3131) => have q3201 := (fun (q3199 : Oom.Holds false q556) =>
       have q3200 := (Oom.fuse_pos _ _ _ _ _ _ q1701 rfl rfl rfl true _ q3194 q3199 :); (q3192 q3193 q3200 q3195 q3196 q3197 :) :); (Oom.pivot _ _ (fun (q3198 : Oom.Miss false q556) => q3191 q3198) q3201 :)
     let q3206 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.ofNat 1) q1617 (Oom.dot (Int.ofNat 1) (Oom.L tax) q1710))))
     let q3207 := Oom.dot (Int.ofNat 3) Oom.dotU q1711
     have q3217 := Oom.fuse_left _ _ _ _ _ _ q1729 (Oom.L tax) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3218 := Oom.fuse_left _ _ _ _ _ _ q3217 q1617 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q3219 := Oom.fuse_cancel _ _ _ _ _ _ q3218 q555 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q3220 := Oom.fuse_cancel _ _ _ _ _ _ q3219 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q3221 := Oom.fuse_both _ _ _ _ _ _ q3220 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
     have q3223 := Oom.fuse_both _ _ _ _ _ _ q1733 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
     have q3227 := fun (q3204 : Oom.Miss false q575 → False) (q3205 : Oom.Miss true q386 → Oom.Miss true q1708 → Oom.Miss true q1714 → Oom.Miss true q3206 → Oom.Miss true q3207 → False) (q3208 : Oom.Miss true q386)
       (q3209 : Oom.Miss true q1693) (q3210 : Oom.Miss true q1620) (q3211 : Oom.Miss true q3130) (q3212 : Oom.Miss true q3131) => have q3225 := (fun (q3214 : Oom.Holds false q575) =>
       have q3215 := (Oom.fuse_pos _ _ _ _ _ _ q1722 rfl rfl rfl true _ q3209 q3214 :); have q3216 := (Oom.fuse_pos _ _ _ _ _ _ q1740 rfl rfl rfl true _ q3210 q3214 :);
       have q3222 := (Oom.fuse_pos _ _ _ _ _ _ q3221 rfl rfl rfl true _ q3211 q3214 :); have q3224 := (Oom.fuse_pos _ _ _ _ _ _ q3223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3212 q3214 :);
       (q3205 q3208 q3215 q3216 q3222 q3224 :) :); (Oom.pivot _ _ (fun (q3213 : Oom.Miss false q575) => q3204 q3213) q3225 :)
     have q3240 := fun (q3228 : Oom.Miss false q1746 → False) (q3229 : Oom.Miss true q1748 → Oom.Miss true q1708 → Oom.Miss true q1714 → Oom.Miss true q3206 → Oom.Miss true q3207 → False) (q3230 : Oom.Miss true q386)
       (q3231 : Oom.Miss true q1708) (q3232 : Oom.Miss true q1714) (q3233 : Oom.Miss true q3206) (q3234 : Oom.Miss true q3207) => have q3236 := (fun (q3235 : Oom.Miss false q1746) => q3228 q3235 :); have q3239 := (fun
       (q3237 : Oom.Holds false q1746) => have q3238 := (Oom.fuse_pos _ _ _ _ _ _ q1761 rfl rfl rfl true _ q3230 q3237 :); (q3229 q3238 q3231 q3232 q3233 q3234 :) :); (Oom.pivot _ _ q3236 q3239 :)
     have q3251 := Oom.fuse_right _ _ _ _ _ _ q1987 q383 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3252 := Oom.fuse_right _ _ _ _ _ _ q3251 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3253 := Oom.fuse_left _ _ _ _ _ _ q3252 (Oom.L tax) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q3254 := Oom.fuse_right _ _ _ _ _ _ q3253 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3255 := Oom.fuse_right _ _ _ _ _ _ q3254 q555 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3256 := Oom.fuse_right _ _ _ _ _ _ q3255 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q3257 := Oom.fuse_cancel _ _ _ _ _ _ q3256 q1945 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3258 := Oom.fuse_both _ _ _ _ _ _ q3257 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
     have q3260 := Oom.fuse_left _ _ _ _ _ _ q3252 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3261 := Oom.fuse_right _ _ _ _ _ _ q3260 q1617 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q3262 := Oom.fuse_right _ _ _ _ _ _ q3261 q555 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q3263 := Oom.fuse_right _ _ _ _ _ _ q3262 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q3264 := Oom.fuse_cancel _ _ _ _ _ _ q3263 q1945 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q3265 := Oom.fuse_both _ _ _ _ _ _ q3264 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
     have q3268 := fun (q3241 : Oom.Miss true q1748 → Oom.Miss true q1708 → Oom.Miss true q1948 → Oom.Miss true q1714 → False) (q3242 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1945 (Oom.dot (Int.ofNat 1)
       (Oom.L tax) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1945 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q3243 : Oom.Miss true q1748) (q3244 : Oom.Miss true q1708)
       (q3245 : Oom.Miss true q1714) (q3246 : Oom.Miss true q3206) (q3247 : Oom.Miss true q3207) => have q3249 := (fun (q3248 : Oom.Miss true q1948) => q3241 q3243 q3244 q3248 q3245 :); have q3267 := (fun (q3250 : Oom.Holds true q1948) =>
       have q3259 := (Oom.fuse_pos _ _ _ _ _ _ q3258 rfl rfl rfl false _ q3246 q3250 :); have q3266 := (Oom.fuse_pos _ _ _ _ _ _ q3265 rfl rfl rfl false _ q3247 q3250 :); (q3242 q3259 q3266 :) :); (Oom.pivot _ _ q3249 q3267 :)
     have q3269 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (tax + 1)))
     have q3288 := fun (q1 : Nat.lt (slack c x) q8) => have q1234 := (fun (q1232 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1216 (Oom.dot (Int.negSucc 0) (Oom.L (slack c x)) Oom.dotZ)))) => And.left
       (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1216 _ _ rfl) q1232) :); have q1310 := (Oom.combine _ _ _ q1230 (And.left q1231) (Oom.FM.Forward.lift1 _ _ q1234 q1309) :);
       have q1311 := (Oom.combine _ _ _ q1200 (And.left (And.right q1201)) (Oom.combine _ _ _ q1213 q1214 q1310) :); have q1312 := (Oom.combine _ _ _ q592 (Oom.FM.Forward.lift1 _ _ q595 q1168) (Oom.combine _ _ _ q1186
       (And.left q1187) q1311) :); have q1313 := (Oom.combine _ _ _ q552 q553 (Oom.combine _ _ _ q569 q572 q1312) :); have q1314 := (Oom.combine _ _ _ q512 q513 (Oom.combine _ _ _ q531 q534 q1313) :); have q3035 := (Oom.combine _ _ _ q3033
       (Oom.FM.Forward.lift1 _ _ q1234 q1309) q3034 :); have q3040 := (Oom.combine _ _ _ q2029 q2996 (Oom.combine _ _ _ q3016 q3035 q3039) :); have q3045 := (Oom.combine _ _ _ q1971 (And.right q1972)
       (Oom.combine _ _ _ q2005 q3040 q3044) :); have q3046 := (Oom.combine _ _ _ q1764 (Oom.FM.Forward.lift2 _ _ _ q1769 q1924 q1943) q3045 :); have q3047 := (Oom.combine _ _ _ q1744 (Oom.FM.Forward.lift1 _ _ q595 q1168) q3046 :);
       have q3048 := (Oom.combine _ _ _ q1690 q553 (Oom.combine _ _ _ q1705 q572 q3047) :); have q3088 := (Oom.combine _ _ _ q1660 (Oom.combine _ _ _ q1675 q534 q3048) q3087 :); have q3089 := (Oom.combine _ _ _ q1598 q1599
       (Oom.combine _ _ _ q1614 q1615 q3088) :); have q3270 := (Oom.combine _ _ _ q3268 (Oom.combine _ _ _ q2005 q3040 q3044) q3269 :); have q3271 := (Oom.combine _ _ _ q3240 (Oom.FM.Forward.lift2 _ _ _ q1769 q1924 q1943) q3270 :);
       have q3272 := (Oom.combine _ _ _ q3227 (Oom.FM.Forward.lift1 _ _ q595 q1168) q3271 :); have q3273 := (Oom.combine _ _ _ q3190 q553 (Oom.combine _ _ _ q3203 q572 q3272) :); have q3274 := (Oom.combine _ _ _ q3164
       (Oom.combine _ _ _ q3177 q534 q3273) q3087 :); have q3275 := (Oom.combine _ _ _ q3109 q1570 (Oom.combine _ _ _ q3128 q3274 q1599) :); have q3276 := (Oom.combine _ _ _ q1539 (Oom.combine _ _ _ q1569 q1570 q3089) q3275 :);
       have q3277 := (Oom.combine _ _ _ q1482 (Oom.combine _ _ _ q1497 q1500 q1513) q3276 :); have q3278 := (Oom.combine _ _ _ q1428 q470 (Oom.combine _ _ _ q1447 q513 q3277) :); have q3279 := (Oom.combine _ _ _ q1347 (Oom.Laws.L_num_lo _ _
       (shield_eq 1000000) 19 rfl) (Oom.combine _ _ _ q1377 q1380 q3278) :); have q3280 := (Oom.combine _ _ _ q422 q471 (Oom.combine _ _ _ q490 q1314 q3279) :); have q3281 := (Oom.combine _ _ _ q368
       (Oom.FM.Forward.lift1 _ _ q371 q381) q3280 :); have q3282 := (Oom.combine _ _ _ q332 (Oom.FM.Forward.lift1 _ _ q335 q345) q3281 :); have q3283 := (Oom.combine _ _ _ q297 (Oom.FM.Forward.lift1 _ _ q300 q310) q3282 :);
       have q3284 := (Oom.combine _ _ _ q262 (Oom.FM.Forward.lift1 _ _ q265 q275) q3283 :); have q3285 := (Oom.combine _ _ _ q179 (Oom.FM.Forward.lift1 _ _ q183 q215) q3284 :); have q3286 := (Oom.combine _ _ _ q102
       (Oom.FM.Forward.lift1 _ _ q106 q139) q3285 :); (Oom.combine _ _ _ q43 (Oom.FM.Forward.lift1 _ _ q46 q57) q3286 :)
     exact Nat.le_of_not_gt q3288)
  let P : t.Protocol :=
    { before := a
      after := b
      limit := x
      next := y
      budget := budget c x
      N := rates m.shape.market
      L := low c.r
      H := high c.r
      tax := tax
      seller := sell
      honest := hon
      modest := hN
      small := htax
      bar := bound
      cheap := by (set_option backward.isDefEq.respectTransparency false in
                   let q3 := Oom.V c.R
                   let q4 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)
                   have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                   have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q10 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                   have q11 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q10
                   have q15 := fun (q2 : Oom.Miss false q4 → False) (q5 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)) → False) => have q13 := (fun (q7 : Oom.Holds false q4) =>
                     have q12 := (Oom.fuse_pos _ _ _ _ _ _ q11 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7 :); (q5 q12 :) :);
                     (Oom.pivot _ _ (fun (q6 : Oom.Miss false q4) => q2 q6) q13 :)
                   let q17 := Oom.V (shield 1000000000000000000 * c.R0)
                   have q19 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q17 q3 _ _ rfl) q16)
                   have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                   have q21 := Oom.fuse_left _ _ _ _ _ _ q20 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q23 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                   have q24 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q23
                   have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                   have q26 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q23
                   have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                   have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   let q33 := Oom.V (shield 1000000000000000000 * c.M)
                   have q35 := fun (q32 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q33 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q33 _ _ _ rfl) q32)
                   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                   have q40 := fun (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q38)
                   have q41 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                   have q42 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q41)
                   have q43 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                   have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q42
                   have q46 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                   have q49 := Oom.fuse_neg _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q45
                   have q50 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q40 q49)
                   have q51 := Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ Oom.miss_zero q50
                   have q52 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q54 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                   have q55 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q54
                   have q56 := Oom.fuse_neg _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q51
                   have q57 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q56
                   have q58 := Oom.fuse_cancel _ _ _ _ _ _ q29 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q57)
                   have q61 := Oom.fuse_left _ _ _ _ _ _ q20 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q54
                   have q64 := Oom.fuse_neg _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                   have q65 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q35 q64)
                   have q66 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ Oom.miss_zero q65
                   have q67 := Oom.fuse_neg _ _ _ _ _ _ q28 rfl rfl rfl false false q66
                   have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q67
                   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q29 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                   have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68)
                   have q72 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q71
                   let q74 := Oom.V c.h
                   let q75 := Oom.V c.dT
                   let q76 := Oom.V c.dp
                   let q77 := Oom.V c.S
                   let q78 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.negSucc 10000) q76 (Oom.dot (Int.ofNat 4) q77 (Oom.dot
                     (Int.negSucc 8) q3 Oom.dotZ))))))
                   have q83 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9)
                   have q84 := Oom.fuse_right _ _ _ _ _ _ q83 q3 (Int.negSucc 8) (Int.negSucc 0) rfl
                   have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q77 (Int.negSucc 3) (Int.ofNat 4) rfl
                   have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q76 (Int.ofNat 10001) (Int.negSucc 10000) rfl
                   have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q94 := fun (q73 : Oom.Miss true q78 → False) (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.ofNat 1) q75 (Oom.dot
                     (Int.ofNat 10001) q76 (Oom.dot (Int.negSucc 3) q77 Oom.dotZ)))))) → False) (q80 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) => have q92 := (fun (q82 : Oom.Holds true q78) =>
                     have q91 := (Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl false _ q80 q82 :); (q79 q91 :) :); (Oom.pivot _ _ (fun (q81 : Oom.Miss true q78) => q73 q81) q92 :)
                   let q96 := Oom.L (budget c x)
                   let q97 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.negSucc 8) q3 Oom.dotZ)))
                   have q102 := Oom.fuse_right _ _ _ _ _ _ q29 q3 (Int.negSucc 8) (Int.negSucc 8) rfl
                   have q103 := Oom.fuse_left _ _ _ _ _ _ q102 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q104 := Oom.fuse_left _ _ _ _ _ _ q103 q76 (Int.negSucc 10000) (Int.negSucc 10000) rfl
                   have q105 := Oom.fuse_left _ _ _ _ _ _ q104 q75 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q106 := Oom.fuse_left _ _ _ _ _ _ q105 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q107 := Oom.fuse_right _ _ _ _ _ _ q106 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q113 := fun (q95 : Oom.Miss false q97 → False) (q98 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.negSucc 0) q75 (Oom.dot
                     (Int.negSucc 10000) q76 (Oom.dot (Int.ofNat 4) q77 Oom.dotZ)))))) → False) (q99 : Oom.Miss true q78) => have q111 := (fun (q101 : Oom.Holds false q97) =>
                     have q110 := (Oom.fuse_pos _ _ _ _ _ _ q109 rfl rfl rfl true _ q99 q101 :); (q98 q110 :) :); (Oom.pivot _ _ (fun (q100 : Oom.Miss false q97) => q95 q100) q111 :)
                   have q114 := Oom.eq_le (budget c x) _ (@Eq.refl ℕ (x / c.r ^ 9 :))
                   have q115 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 8) (Int.ofNat 9) rfl
                   have q116 := Oom.fuse_right _ _ _ _ _ _ q115 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                   let q117 := Oom.L (x / c.r ^ 9)
                   have q118 := Oom.fuse_left _ _ _ _ _ _ q116 q117 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q96 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q121 := Oom.fuse_cancel _ _ _ _ _ _ q29 q3 (Int.ofNat 9) (Int.negSucc 8) rfl
                   have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q117 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q126 := Oom.L (c.r ^ 9)
                   have q128 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (x / c.r ^ 9 :))
                   have q130 := fun (q125 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 (Oom.dot (Int.negSucc 0) q126 (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))))) (q127 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 Oom.dotZ))) => And.left q128 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q117 _ _ _ (@Oom.Order.step _ _ _ q126 _ _ rfl) rfl) q125) q127
                   have q131 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q132 := Oom.fuse_left _ _ _ _ _ _ q131 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q135 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                   have q136 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
                   have q137 := Oom.fuse_right _ _ _ _ _ _ q136 q3 (Int.negSucc 8) (Int.ofNat 1) rfl
                   let q138 := Oom.L c.r
                   have q139 := Oom.fuse_left _ _ _ _ _ _ q137 q138 (Int.negSucc 8) (Int.negSucc 0) rfl
                   have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q126 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q144 := fun (q142 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q138 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                     (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q138 _ _ rfl) q142)
                   have q145 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q146 := Oom.fuse_left _ _ _ _ _ _ q145 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q138 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q149 := Oom.fuse_cancel _ _ _ _ _ _ q29 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q152 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                   have q153 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)) :) q152
                   have q154 := Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q153
                   have q155 := Oom.fuse_neg _ _ _ _ _ _ q148 rfl rfl rfl false false q154
                   have q156 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q144 q155)
                   have q157 := Oom.fuse_cancel _ _ _ _ _ _ q149 q138 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q159 := Oom.fuse_pos _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q156
                   have q160 := Oom.fuse_neg _ _ _ _ _ _ q141 rfl rfl rfl false false q159
                   have q161 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.negSucc 8) q138 Oom.dotZ)))) _ q135 q160
                   have q162 := Oom.fuse_cancel _ _ _ _ _ _ q121 q126 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q164 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q161)
                   have q165 := Oom.fuse_neg _ _ _ _ _ _ q134 rfl rfl rfl false false q164
                   have q166 := Oom.fuse_both _ _ _ _ _ _ q29 q3 (Int.ofNat 9) (Int.ofNat 4000) (Int.ofNat 4009) rfl
                   have q167 := Oom.fuse_right _ _ _ _ _ _ q166 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q168 := Oom.fuse_right _ _ _ _ _ _ q167 q76 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q169 := Oom.fuse_right _ _ _ _ _ _ q168 q75 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q170 := Oom.fuse_right _ _ _ _ _ _ q169 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q173 := Oom.fuse_left _ _ _ _ _ _ q29 q3 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                   have q174 := Oom.fuse_left _ _ _ _ _ _ q173 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q175 := Oom.fuse_left _ _ _ _ _ _ q174 q76 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q176 := Oom.fuse_both _ _ _ _ _ _ q175 q75 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                   have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q179 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                   have q180 := Oom.fuse_left _ _ _ _ _ _ q179 q3 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                   have q181 := Oom.fuse_left _ _ _ _ _ _ q180 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q182 := Oom.fuse_both _ _ _ _ _ _ q181 q76 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                   have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q75 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                   have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q185 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                   have q186 := Oom.fuse_left _ _ _ _ _ _ q185 q3 (Int.ofNat 4009) (Int.ofNat 4009) (@Eq.refl ℤ (Int.ofNat 4009))
                   have q187 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                   have q188 := Oom.fuse_both _ _ _ _ _ _ q186 q77 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q187
                   have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q76 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q191 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                   have q192 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995990)
                   have q193 := Oom.fuse_both _ _ _ _ _ _ q191 q3 (Int.ofNat 4009) (Int.negSucc 999999999999999999999999999999999999)
                     (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995990) q192
                   have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q77 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q196 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q72)
                   have q197 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995991)
                     (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995991000000000000000000000000000000000000000000000000000001)
                   have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q3 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995990) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q199 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995991000000000000000000000000000000000000000000000000000000)
                   have q200 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q199
                   have q201 := Oom.fuse_pos _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196
                   let q203 := Oom.V (shield 1000000000000000000 * c.dS)
                   have q205 := fun (q202 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q77 (Oom.dot (Int.negSucc 0) q203 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q203 q77 _ _ rfl) q202)
                   have q206 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                   have q207 := Oom.fuse_left _ _ _ _ _ _ q206 q203 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q77 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q210 := Oom.fuse_right _ _ _ _ _ _ q25 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q211 := Oom.fuse_left _ _ _ _ _ _ q210 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q203 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q216 := fun (q214 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                     (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q214)
                   have q217 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q218 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q221 := Oom.fuse_cancel _ _ _ _ _ _ q29 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                   have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q224 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                   have q225 := Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q224
                   have q226 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q225
                   have q227 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q216 q226)
                   have q228 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q227
                   have q231 := Oom.fuse_neg _ _ _ _ _ _ q213 rfl rfl rfl false false q230
                   have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q231
                   have q233 := Oom.fuse_cancel _ _ _ _ _ _ q29 q3 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                   have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
                   have q237 := Oom.fuse_neg _ _ _ _ _ _ q209 rfl rfl rfl false false q236
                   have q238 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q205 q237)
                   have q239 := Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl true _ q201 q238
                   have q242 := fun (q240 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q76 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q76 _ _ rfl) q240)
                   have q243 := Oom.fuse_right _ _ _ _ _ _ q20 q77 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q244 := Oom.fuse_left _ _ _ _ _ _ q243 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q76 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q247 := Oom.fuse_cancel _ _ _ _ _ _ q29 q77 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                   have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q250 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q77 Oom.dotZ)))
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                   have q251 := Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q250
                   have q252 := Oom.fuse_neg _ _ _ _ _ _ q246 rfl rfl rfl false false q251
                   have q253 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q242 q252)
                   have q254 := Oom.fuse_pos _ _ _ _ _ _ q190 rfl rfl rfl true _ q239 q253
                   let q256 := Oom.V (shield 1000000000000000000 * c.dJ)
                   have q258 := fun (q255 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 0) q256 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q256 q75 _ _ rfl) q255)
                   have q259 := Oom.fuse_right _ _ _ _ _ _ q20 q76 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                   have q260 := Oom.fuse_left _ _ _ _ _ _ q259 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q75 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q263 := Oom.fuse_right _ _ _ _ _ _ q25 q76 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q264 := Oom.fuse_left _ _ _ _ _ _ q263 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                   have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q256 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q269 := fun (q267 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                     (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q267)
                   have q270 := Oom.fuse_right _ _ _ _ _ _ q20 q76 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q271 := Oom.fuse_left _ _ _ _ _ _ q270 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q29 q76 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q277 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q76 Oom.dotZ)))
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                   have q278 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q277
                   have q279 := Oom.fuse_neg _ _ _ _ _ _ q273 rfl rfl rfl false false q278
                   have q280 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q269 q279)
                   have q281 := Oom.fuse_cancel _ _ _ _ _ _ q274 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q280
                   have q284 := Oom.fuse_neg _ _ _ _ _ _ q266 rfl rfl rfl false false q283
                   have q285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q256 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q284
                   have q286 := Oom.fuse_cancel _ _ _ _ _ _ q29 q76 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q256 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q285)
                   have q290 := Oom.fuse_neg _ _ _ _ _ _ q262 rfl rfl rfl false false q289
                   have q291 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q258 q290)
                   have q292 := Oom.fuse_pos _ _ _ _ _ _ q184 rfl rfl rfl true _ q254 q291
                   have q295 := fun (q293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q74 _ _ rfl) q293)
                   have q296 := Oom.fuse_right _ _ _ _ _ _ q20 q75 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                   have q297 := Oom.fuse_left _ _ _ _ _ _ q296 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q74 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q29 q75 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                   have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q303 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q75 Oom.dotZ)))
                     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                   have q304 := Oom.fuse_pos _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q303
                   have q305 := Oom.fuse_neg _ _ _ _ _ _ q299 rfl rfl rfl false false q304
                   have q306 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q295 q305)
                   have q307 := Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ q292 q306
                   have q310 := fun (q308 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.negSucc 0) (Oom.L (target c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ lo (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ _ _ _ _ rfl) q308)
                   have q311 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.ofNat 4000) (Int.negSucc 3999) rfl
                   have q312 := Oom.fuse_right _ _ _ _ _ _ q311 q77 (Int.ofNat 4) (Int.negSucc 3) rfl
                   have q313 := Oom.fuse_right _ _ _ _ _ _ q312 q76 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                   have q314 := Oom.fuse_right _ _ _ _ _ _ q313 q75 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q315 := Oom.fuse_right _ _ _ _ _ _ q314 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q316 := Oom.fuse_left _ _ _ _ _ _ q315 (Oom.L (target c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q319 := Oom.fuse_cancel _ _ _ _ _ _ q29 q3 (Int.negSucc 3999) (Int.ofNat 4000) rfl
                   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q77 (Int.negSucc 3) (Int.ofNat 4) rfl
                   have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q76 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                   have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q75 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 (Oom.L (target c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   let q327 := Oom.L (c.E / c.r ^ shield 4000)
                   have q329 := fun (q326 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (target c)) (Oom.dot (Int.negSucc 0) q327 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q327 _ _ _ rfl) q326)
                   let q331 := Oom.L (c.r ^ shield 4000)
                   let q332 := Oom.L c.E
                   let q334 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q331 Oom.dotZ)
                   have q335 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                   have q336 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q335)
                   have q337 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q335)
                   have q338 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q337)
                   have q339 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q335)
                   have q340 := Binary.div (Binary.mul (Binary.pow c.h q335) q338) (Binary.pow 4 q339)
                   have q341 := Binary.mul q336 (Oom.binary_eq _ _ (Scale.P_eq c) q340)
                   have q342 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q335)
                   have q344 := fun (q330 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q327 (Oom.dot (Int.ofNat 1) q331 (Oom.dot (Int.negSucc 0) q332 Oom.dotZ))))) (q333 : Oom.Miss false q334) =>
                     Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q341) (Binary.pow (shield 4000) q342) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q327 _ _ _ (@Oom.Order.step _ _ q332 q331 _ _ rfl) rfl) q330) q333
                   have q345 := Oom.fuse_left _ _ _ _ _ _ q315 q332 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q346 := Oom.fuse_left _ _ _ _ _ _ q345 q331 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q327 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q349 := Oom.fuse_left _ _ _ _ _ _ q319 q77 (Int.negSucc 3) (Int.negSucc 3) rfl
                   have q350 := Oom.fuse_left _ _ _ _ _ _ q349 q76 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                   have q351 := Oom.fuse_left _ _ _ _ _ _ q350 q75 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q352 := Oom.fuse_left _ _ _ _ _ _ q351 q74 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q353 := Oom.fuse_left _ _ _ _ _ _ q352 q332 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q331 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q356 := Oom.fuse_cancel _ _ _ _ _ _ q29 q77 (Int.negSucc 3) (Int.ofNat 4) rfl
                   have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q76 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                   have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q332 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   let q363 := Oom.L (c.T * c.P)
                   let q364 := Oom.dot (Int.negSucc 0) q363 Oom.dotZ
                   have q366 := fun (q362 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q332 q364))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q363 q332 _ q364 rfl) q362)
                   have q367 := Oom.fuse_right _ _ _ _ _ _ q20 q77 (Int.ofNat 4) (Int.negSucc 3) rfl
                   have q368 := Oom.fuse_right _ _ _ _ _ _ q367 q76 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                   have q369 := Oom.fuse_right _ _ _ _ _ _ q368 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q370 := Oom.fuse_right _ _ _ _ _ _ q369 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q371 := Oom.fuse_left _ _ _ _ _ _ q370 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q332 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   let q375 := Oom.L c.P
                   let q376 := Oom.L c.T
                   have q380 := fun (q374 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q363 (Oom.dot (Int.negSucc 0) q375 (Oom.dot (Int.negSucc 0) q376 Oom.dotZ))))) (q377 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q376 Oom.dotZ))) (q378 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q375 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q363 _ _ _ (@Oom.Order.step _ _ q376 q375 _ _ rfl) rfl) q374) q377 q378
                   have q381 := Oom.fuse_left _ _ _ _ _ _ q369 q376 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q382 := Oom.fuse_right _ _ _ _ _ _ q381 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q383 := Oom.fuse_left _ _ _ _ _ _ q382 q375 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q363 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q386 := Oom.fuse_left _ _ _ _ _ _ q357 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q387 := Oom.fuse_left _ _ _ _ _ _ q386 q376 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 q375 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q393 := fun (q391 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q376 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                     (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q376 _ _ rfl) q391)
                   have q394 := Oom.fuse_right _ _ _ _ _ _ q20 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q395 := Oom.fuse_left _ _ _ _ _ _ q394 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q376 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q398 := Oom.fuse_cancel _ _ _ _ _ _ q29 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q401 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                   have q402 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q75 Oom.dotZ)) :) q401
                   have q403 := Oom.fuse_pos _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q402
                   have q404 := Oom.fuse_neg _ _ _ _ _ _ q397 rfl rfl rfl false false q403
                   have q405 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q393 q404)
                   have q406 := Oom.fuse_cancel _ _ _ _ _ _ q398 q376 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q405
                   let q410 := 2 ^ c.h
                   let q411 := Oom.L (q410 * c.h / c.s ^ 4)
                   let q412 := Oom.dot (Int.negSucc 0) q411 Oom.dotZ
                   have q414 := fun (q409 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q375 q412))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q411 q375 _ q412 rfl) q409)
                   have q415 := Oom.fuse_right _ _ _ _ _ _ q368 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q416 := Oom.fuse_left _ _ _ _ _ _ q415 q411 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q375 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q420 := Oom.L (c.s ^ 4)
                   let q421 := Oom.L (q410 * c.h)
                   let q422 := Oom.dot (Int.negSucc 0) q421 Oom.dotZ
                   let q424 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q420 Oom.dotZ)
                   have q426 := fun (q419 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q411 (Oom.dot (Int.ofNat 1) q420 q422)))) (q423 : Oom.Miss false q424) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
                     (Binary.pow c.h q335) q338) (Binary.pow 4 q339) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q411 _ _ _ (@Oom.Order.step _ _ q421 q420 _ q422 rfl) rfl) q419) q423
                   have q427 := Oom.fuse_left _ _ _ _ _ _ q415 q421 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q428 := Oom.fuse_left _ _ _ _ _ _ q427 q420 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q411 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q431 := Oom.fuse_left _ _ _ _ _ _ q356 q76 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                   have q432 := Oom.fuse_left _ _ _ _ _ _ q431 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q433 := Oom.fuse_left _ _ _ _ _ _ q432 q421 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q420 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q436 := Oom.fuse_cancel _ _ _ _ _ _ q29 q76 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                   have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q421 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   let q441 := Oom.L c.h
                   let q442 := Oom.dot (Int.negSucc 0) (Oom.L q410) Oom.dotZ
                   have q446 := fun (q440 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q421 (Oom.dot (Int.negSucc 0) q441 q442)))) (q443 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q442))
                     (q444 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q441 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q421 _ _ _
                     (@Oom.Order.step _ _ _ q441 _ q442 rfl) rfl) q440) q443 q444
                   have q447 := Oom.fuse_right _ _ _ _ _ _ q20 q76 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                   have q448 := Oom.fuse_right _ _ _ _ _ _ q447 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q449 := Oom.fuse_left _ _ _ _ _ _ q448 (Oom.L q410) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q450 := Oom.fuse_left _ _ _ _ _ _ q449 q441 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q421 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q453 := Oom.fuse_left _ _ _ _ _ _ q436 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q454 := Oom.fuse_left _ _ _ _ _ _ q453 (Oom.L q410) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q441 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q457 := Oom.fuse_cancel _ _ _ _ _ _ q29 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 (Oom.L q410) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q460 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q410) (Oom.dot (Int.negSucc 0) q74 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q410))
                   have q461 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q460
                   let q463 := Oom.L (c.p ^ shield 10000)
                   let q464 := Oom.dot (Int.negSucc 0) q463 Oom.dotZ
                   have q466 := fun (q462 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q441 q464))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
                     (@Oom.Order.step _ _ q463 q441 _ q464 rfl) q462)
                   have q467 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                   have q468 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                   have q469 := Oom.fuse_right _ _ _ _ _ _ q468 q76 (Int.negSucc 9999) (Int.ofNat 1) rfl
                   let q470 := Oom.L c.p
                   have q471 := Oom.fuse_left _ _ _ _ _ _ q469 q470 (Int.negSucc 9999) (Int.negSucc 0) rfl
                   have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q463 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q476 := fun (q474 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q470 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                     (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q470 _ _ rfl) q474)
                   have q477 := Oom.fuse_right _ _ _ _ _ _ q20 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q478 := Oom.fuse_left _ _ _ _ _ _ q477 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q470 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q481 := Oom.fuse_cancel _ _ _ _ _ _ q29 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q484 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                   have q485 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q76 Oom.dotZ)) :) q484
                   have q486 := Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q485
                   have q487 := Oom.fuse_neg _ _ _ _ _ _ q480 rfl rfl rfl false false q486
                   have q488 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q476 q487)
                   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q481 q470 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q491 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q488
                   have q492 := Oom.fuse_neg _ _ _ _ _ _ q473 rfl rfl rfl false false q491
                   have q493 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q463 (Oom.dot (Int.negSucc 9999) q470 Oom.dotZ)))) _ q467 q492
                   have q494 := Oom.fuse_cancel _ _ _ _ _ _ q436 q463 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q493)
                   have q497 := Oom.fuse_left _ _ _ _ _ _ q447 q463 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q441 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q500 := Oom.fuse_neg _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q496
                   have q501 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q466 q500)
                   have q502 := Oom.fuse_pos _ _ _ _ _ _ q456 rfl rfl rfl true _ q461 q501
                   have q503 := Oom.fuse_neg _ _ _ _ _ _ q452 rfl rfl rfl false false q502
                   have q504 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                   have q505 := Oom.fuse_right _ _ _ _ _ _ q504 q76 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                   have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q75 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q508 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                   have q509 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                   have q510 := Oom.fuse_right _ _ _ _ _ _ q508 q77 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q509
                   have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q76 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q513 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                   have q514 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                   have q515 := Oom.fuse_right _ _ _ _ _ _ q513 q3 (Int.negSucc 999999999999999999999999999999999999)
                     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q514
                   have q516 := Oom.fuse_cancel _ _ _ _ _ _ q515 q77 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q518 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q520 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q521 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q520
                   have q522 := Oom.fuse_pos _ _ _ _ _ _ q521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q523 := Oom.fuse_pos _ _ _ _ _ _ q517 rfl rfl rfl false _ q522 q238
                   have q524 := Oom.fuse_pos _ _ _ _ _ _ q512 rfl rfl rfl false _ q523 q253
                   have q525 := Oom.fuse_pos _ _ _ _ _ _ q507 rfl rfl rfl false _ q524 q291
                   have q526 := Oom.fuse_right _ _ _ _ _ _ q29 q75 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                   have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q529 := Oom.fuse_pos _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q525 q306
                   have q530 := Oom.fuse_right _ _ _ _ _ _ q29 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 (Oom.L q410) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q533 := Oom.fuse_pos _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q529 q460
                   let q534 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q421 (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.negSucc 9999) q76 Oom.dotZ)))
                   have q535 := Oom.FM.Forward.constImp (Oom.Miss false q534) _ q533
                   have q536 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                   have q537 := Oom.fuse_right _ _ _ _ _ _ q536 q77 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                   have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q76 (Int.negSucc 9999) (Int.ofNat 1) rfl
                   have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q540 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                   have q541 := Oom.fuse_right _ _ _ _ _ _ q540 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                   have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q77 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q544 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000)
                     (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 q3 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q546 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q547 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q546
                   have q548 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q549 := Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl false _ q548 q238
                   have q550 := Oom.fuse_pos _ _ _ _ _ _ q539 rfl rfl rfl false _ q549 q253
                   have q551 := Oom.fuse_right _ _ _ _ _ _ q29 q76 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 q441 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q554 := Oom.fuse_pos _ _ _ _ _ _ q553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q550 q501
                   have q555 := Oom.FM.Forward.constImp (Oom.Miss false q534) _ q554
                   have q556 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q446 q503 q535 q555)
                   have q557 := Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl true _ Oom.miss_zero q556
                   have q558 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                   have q559 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                   have q560 := Oom.fuse_right _ _ _ _ _ _ q559 q77 (Int.ofNat 4) (Int.negSucc 0) rfl
                   have q561 := Oom.fuse_left _ _ _ _ _ _ q560 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                   have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q420 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q564 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                   have q565 := Oom.fuse_right _ _ _ _ _ _ q20 q77 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q566 := Oom.fuse_left _ _ _ _ _ _ q565 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q569 := Oom.fuse_cancel _ _ _ _ _ _ q29 q77 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q572 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                   have q573 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q77 Oom.dotZ)) :) q572
                   have q574 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q573
                   have q575 := Oom.fuse_neg _ _ _ _ _ _ q568 rfl rfl rfl false false q574
                   have q576 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q564 q575
                   have q577 := Oom.fuse_cancel _ _ _ _ _ _ q569 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q579 := Oom.fuse_pos _ _ _ _ _ _ q578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q576)
                   have q580 := Oom.fuse_neg _ _ _ _ _ _ q563 rfl rfl rfl false false q579
                   have q581 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                   have q582 := Oom.fuse_right _ _ _ _ _ _ q581 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                   have q583 := Oom.fuse_cancel _ _ _ _ _ _ q582 q77 (Int.negSucc 3) (Int.ofNat 1) rfl
                   have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q585 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q3 (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q587 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q588 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q587
                   have q589 := Oom.fuse_pos _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196
                   have q590 := Oom.fuse_pos _ _ _ _ _ _ q584 rfl rfl rfl true _ q589 q238
                   have q591 := Oom.fuse_cancel _ _ _ _ _ _ q367 q420 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q593 := Oom.fuse_neg _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q590
                   have q594 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q420 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q424) _ q558 q580 q593
                   have q595 := Oom.fuse_pos _ _ _ _ _ _ q435 rfl rfl rfl true _ q557 (Oom.FM.Forward.toHolds _ _ q594)
                   have q596 := Oom.fuse_neg _ _ _ _ _ _ q430 rfl rfl rfl false false q595
                   have q597 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                   have q598 := Oom.fuse_right _ _ _ _ _ _ q559 q77 (Int.negSucc 3) (Int.ofNat 1) rfl
                   have q599 := Oom.fuse_left _ _ _ _ _ _ q598 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                   have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q420 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q604 := fun (q602 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                     (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q602)
                   have q605 := Oom.fuse_right _ _ _ _ _ _ q20 q77 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q606 := Oom.fuse_left _ _ _ _ _ _ q605 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q609 := Oom.fuse_cancel _ _ _ _ _ _ q29 q77 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q612 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                   have q613 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q77 Oom.dotZ)) :) q612
                   have q614 := Oom.fuse_pos _ _ _ _ _ _ q611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q613
                   have q615 := Oom.fuse_neg _ _ _ _ _ _ q608 rfl rfl rfl false false q614
                   have q616 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q604 q615)
                   have q617 := Oom.fuse_cancel _ _ _ _ _ _ q609 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q619 := Oom.fuse_pos _ _ _ _ _ _ q618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q616
                   have q620 := Oom.fuse_neg _ _ _ _ _ _ q601 rfl rfl rfl false false q619
                   have q621 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q420 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q597 q620
                   have q622 := Oom.fuse_right _ _ _ _ _ _ q29 q77 (Int.negSucc 3) (Int.negSucc 3) rfl
                   have q623 := Oom.fuse_cancel _ _ _ _ _ _ q622 q420 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q625 := Oom.fuse_pos _ _ _ _ _ _ q588 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q626 := Oom.fuse_pos _ _ _ _ _ _ q584 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q625 q238
                   have q627 := Oom.fuse_pos _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q626 (Oom.FM.Forward.toHolds _ _ q621)
                   let q628 := Oom.dot (Int.negSucc 9999) q76 (Oom.dot (Int.ofNat 4) q77 Oom.dotZ)
                   have q629 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q411 (Oom.dot (Int.negSucc 0) q74 q628)))) _ q627
                   have q630 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q426 q596 q629)
                   have q631 := Oom.fuse_cancel _ _ _ _ _ _ q357 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q411 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q634 := Oom.fuse_pos _ _ _ _ _ _ q633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q630
                   have q635 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl false false q634
                   have q636 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q414 q635)
                   have q637 := Oom.fuse_pos _ _ _ _ _ _ q390 rfl rfl rfl true _ q408 q636
                   have q638 := Oom.fuse_neg _ _ _ _ _ _ q385 rfl rfl rfl false false q637
                   have q639 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                   have q640 := Oom.fuse_right _ _ _ _ _ _ q639 q77 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                   have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 q76 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q643 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q645 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q646 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q645
                   have q647 := Oom.fuse_pos _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q648 := Oom.fuse_right _ _ _ _ _ _ q508 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                   have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q77 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q651 := Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q647 q238
                   have q652 := Oom.fuse_pos _ _ _ _ _ _ q642 rfl rfl rfl false _ q651 q253
                   have q653 := Oom.fuse_right _ _ _ _ _ _ q29 q76 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                   have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q656 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q652 q291
                   have q657 := Oom.fuse_right _ _ _ _ _ _ q29 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q376 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q660 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q656 q405
                   let q661 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q363 (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.negSucc 0) q75 q628)))
                   have q662 := Oom.FM.Forward.constImp (Oom.Miss false q661) _ q660
                   have q663 := Oom.fuse_right _ _ _ _ _ _ q29 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q664 := Oom.fuse_right _ _ _ _ _ _ q663 q76 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q665 := Oom.fuse_right _ _ _ _ _ _ q664 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q375 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q668 := Oom.fuse_left _ _ _ _ _ _ q29 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q669 := Oom.fuse_left _ _ _ _ _ _ q668 q76 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q670 := Oom.fuse_right _ _ _ _ _ _ q669 q75 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                   have q671 := Oom.fuse_cancel _ _ _ _ _ _ q670 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q673 := Oom.fuse_left _ _ _ _ _ _ q504 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q674 := Oom.fuse_both _ _ _ _ _ _ q673 q76 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                   have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q75 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q677 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                   have q678 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                   have q679 := Oom.fuse_both _ _ _ _ _ _ q677 q77 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q678
                   have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 q76 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q682 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                   have q683 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                   have q684 := Oom.fuse_right _ _ _ _ _ _ q682 q3 (Int.negSucc 999999999999999999999999999999999999)
                     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q683
                   have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q77 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q687 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q689 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q690 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q689
                   have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q692 := Oom.fuse_pos _ _ _ _ _ _ q686 rfl rfl rfl false _ q691 q238
                   have q693 := Oom.fuse_pos _ _ _ _ _ _ q681 rfl rfl rfl false _ q692 q253
                   have q694 := Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl false _ q693 q291
                   have q695 := Oom.fuse_pos _ _ _ _ _ _ q672 rfl rfl rfl false _ q694 q306
                   have q696 := Oom.fuse_pos _ _ _ _ _ _ q667 rfl rfl rfl false _ q695 q636
                   have q697 := Oom.FM.Forward.constImp (Oom.Miss false q661) _ q696
                   have q698 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q380 q638 q662 q697)
                   have q699 := Oom.fuse_cancel _ _ _ _ _ _ q359 q363 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q701 := Oom.fuse_pos _ _ _ _ _ _ q700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q698
                   have q702 := Oom.fuse_neg _ _ _ _ _ _ q373 rfl rfl rfl false false q701
                   have q703 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q366 q702)
                   have q704 := Oom.fuse_pos _ _ _ _ _ _ q361 rfl rfl rfl true _ Oom.miss_zero q703
                   have q705 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
                   have q706 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4000)
                   have q707 := Oom.fuse_right _ _ _ _ _ _ q706 q3 (Int.ofNat 4000) (Int.negSucc 0) rfl
                   have q708 := Oom.fuse_left _ _ _ _ _ _ q707 q138 (Int.ofNat 4000) (Int.ofNat 1) rfl
                   have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q711 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                   have q712 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q713 := Oom.fuse_left _ _ _ _ _ _ q712 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 q138 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q716 := Oom.fuse_cancel _ _ _ _ _ _ q29 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q719 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                   have q720 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)) :) q719
                   have q721 := Oom.fuse_pos _ _ _ _ _ _ q718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q720
                   have q722 := Oom.fuse_neg _ _ _ _ _ _ q715 rfl rfl rfl false false q721
                   have q723 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q138 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ q711 q722
                   have q724 := Oom.fuse_cancel _ _ _ _ _ _ q716 q138 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q726 := Oom.fuse_pos _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q723)
                   have q727 := Oom.fuse_neg _ _ _ _ _ _ q710 rfl rfl rfl false false q726
                   have q728 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000001)
                   have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q3 (Int.negSucc 3999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q730 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000)
                   have q731 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q730
                   have q732 := Oom.fuse_pos _ _ _ _ _ _ q731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196
                   have q733 := Oom.fuse_cancel _ _ _ _ _ _ q311 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q735 := Oom.fuse_neg _ _ _ _ _ _ q734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q732
                   have q736 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q331 (Oom.dot (Int.ofNat 4000) q138 Oom.dotZ)))) (Oom.Miss false q334) _ q705 q727 q735
                   have q737 := Oom.fuse_pos _ _ _ _ _ _ q355 rfl rfl rfl true _ q704 (Oom.FM.Forward.toHolds _ _ q736)
                   have q738 := Oom.fuse_neg _ _ _ _ _ _ q348 rfl rfl rfl false false q737
                   have q739 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
                   have q740 := Oom.fuse_right _ _ _ _ _ _ q706 q3 (Int.negSucc 3999) (Int.ofNat 1) rfl
                   have q741 := Oom.fuse_left _ _ _ _ _ _ q740 q138 (Int.negSucc 3999) (Int.negSucc 0) rfl
                   have q742 := Oom.fuse_cancel _ _ _ _ _ _ q741 q331 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q744 := Oom.fuse_neg _ _ _ _ _ _ q743 rfl rfl rfl false false q159
                   have q745 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q331 (Oom.dot (Int.negSucc 3999) q138 Oom.dotZ)))) _ q739 q744
                   have q746 := Oom.fuse_right _ _ _ _ _ _ q29 q3 (Int.negSucc 3999) (Int.negSucc 3999) rfl
                   have q747 := Oom.fuse_cancel _ _ _ _ _ _ q746 q331 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q748 := Oom.fuse_both _ _ _ _ _ _ q747 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q749 := Oom.fuse_pos _ _ _ _ _ _ q731 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q750 := Oom.fuse_pos _ _ _ _ _ _ q748 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q749 (Oom.FM.Forward.toHolds _ _ q745)
                   have q751 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q327 (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.negSucc 9999) q76 (Oom.dot
                     (Int.ofNat 4) q77 (Oom.dot (Int.ofNat 4000) q3 Oom.dotZ)))))))) _ q750
                   have q752 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q344 q738 q751)
                   have q753 := Oom.fuse_cancel _ _ _ _ _ _ q323 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q755 := Oom.fuse_pos _ _ _ _ _ _ q754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q752
                   have q756 := Oom.fuse_left _ _ _ _ _ _ q315 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 (Oom.L (target c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q759 := Oom.fuse_neg _ _ _ _ _ _ q758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q755
                   have q760 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q329 q759)
                   have q761 := Oom.fuse_pos _ _ _ _ _ _ q325 rfl rfl rfl true _ Oom.miss_zero q760
                   have q762 := Oom.fuse_neg _ _ _ _ _ _ q318 rfl rfl rfl false false q761
                   have q763 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q310 q762)
                   have q764 := Oom.fuse_pos _ _ _ _ _ _ q172 rfl rfl rfl true _ q307 q763
                   have q765 := Oom.fuse_cancel _ _ _ _ _ _ q116 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q767 := Oom.fuse_neg _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q764
                   have q768 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q130 q165 q767)
                   have q769 := Oom.fuse_pos _ _ _ _ _ _ q124 rfl rfl rfl true _ Oom.miss_zero q768
                   have q770 := Oom.fuse_neg _ _ _ _ _ _ q120 rfl rfl rfl false false q769
                   have q771 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 (Oom.dot (Int.ofNat 1) q117 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q114) q770
                   let q773 := Oom.L (c.E * c.p)
                   let q774 := Oom.dot (Int.negSucc 0) q773 Oom.dotZ
                   have q777 := Oom.fuse_right _ _ _ _ _ _ q367 q76 (Int.negSucc 10000) (Int.ofNat 10001) rfl
                   have q778 := Oom.fuse_right _ _ _ _ _ _ q777 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q779 := Oom.fuse_right _ _ _ _ _ _ q778 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q780 := Oom.fuse_left _ _ _ _ _ _ q779 q773 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q783 := Oom.fuse_cancel _ _ _ _ _ _ q356 q76 (Int.ofNat 10001) (Int.negSucc 10000) rfl
                   have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q773 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q788 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (c.E * c.p))
                   have q789 := Oom.fuse_left _ _ _ _ _ _ q779 q470 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q790 := Oom.fuse_left _ _ _ _ _ _ q789 q332 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q773 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q793 := Oom.fuse_both _ _ _ _ _ _ q356 q76 (Int.ofNat 10001) (Int.negSucc 9999) (Int.ofNat 1) rfl
                   have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q795 := Oom.fuse_cancel _ _ _ _ _ _ q794 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q796 := Oom.fuse_left _ _ _ _ _ _ q795 q470 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q332 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q799 := Oom.fuse_pos _ _ _ _ _ _ q798 rfl rfl rfl true _ q491 q703
                   have q800 := Oom.fuse_neg _ _ _ _ _ _ q792 rfl rfl rfl false false q799
                   have q801 := Oom.fuse_right _ _ _ _ _ _ q664 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q802 := Oom.fuse_right _ _ _ _ _ _ q801 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 q332 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q805 := Oom.fuse_left _ _ _ _ _ _ q179 q77 (Int.ofNat 4) (Int.ofNat 4) rfl
                   have q806 := Oom.fuse_both _ _ _ _ _ _ q805 q76 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                   have q807 := Oom.fuse_cancel _ _ _ _ _ _ q806 q75 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q809 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
                     (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q810 := Oom.fuse_cancel _ _ _ _ _ _ q809 q3 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q811 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q812 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q811
                   have q813 := Oom.fuse_pos _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q814 := Oom.fuse_right _ _ _ _ _ _ q191 q3 (Int.negSucc 999999999999999999999999999999999999)
                     (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) rfl
                   have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q77 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q817 := Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q813 q238
                   have q818 := Oom.fuse_both _ _ _ _ _ _ q185 q77 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) rfl
                   have q819 := Oom.fuse_cancel _ _ _ _ _ _ q818 q76 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q820 := Oom.fuse_both _ _ _ _ _ _ q819 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q821 := Oom.fuse_pos _ _ _ _ _ _ q820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q817 q253
                   have q822 := Oom.fuse_pos _ _ _ _ _ _ q808 rfl rfl rfl false _ q821 q291
                   have q823 := Oom.fuse_both _ _ _ _ _ _ q669 q75 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                   have q824 := Oom.fuse_cancel _ _ _ _ _ _ q823 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q825 := Oom.fuse_both _ _ _ _ _ _ q824 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q826 := Oom.fuse_pos _ _ _ _ _ _ q825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q822 q306
                   have q827 := Oom.fuse_pos _ _ _ _ _ _ q804 rfl rfl rfl false _ q826 q703
                   let q828 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q773 (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.negSucc 10000) q76 (Oom.dot (Int.ofNat 4) q77 Oom.dotZ)))))
                   have q829 := Oom.FM.Forward.constImp (Oom.Miss false q828) _ q827
                   have q830 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q832 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q833 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q832
                   have q834 := Oom.fuse_pos _ _ _ _ _ _ q833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q196
                   have q835 := Oom.fuse_right _ _ _ _ _ _ q504 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                   have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q77 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q838 := Oom.fuse_pos _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q834 q238
                   have q839 := Oom.fuse_right _ _ _ _ _ _ q29 q77 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q842 := Oom.fuse_pos _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q838 q253
                   have q843 := Oom.fuse_right _ _ _ _ _ _ q29 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q844 := Oom.fuse_cancel _ _ _ _ _ _ q843 q470 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q846 := Oom.fuse_pos _ _ _ _ _ _ q845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q842 q488
                   have q847 := Oom.FM.Forward.constImp (Oom.Miss false q828) _ q846
                   have q848 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q773 (Oom.dot (Int.negSucc 0) q332 (Oom.dot (Int.negSucc 0) q470 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q332 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q470 Oom.dotZ))) _ q788 q800 q829 q847
                   have q849 := Oom.fuse_pos _ _ _ _ _ _ q787 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q848)
                   have q850 := Oom.fuse_neg _ _ _ _ _ _ q782 rfl rfl rfl true true q849
                   let q853 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q773 (Oom.dot (Int.negSucc 0) (Oom.L x) Oom.dotZ))
                   have q858 := Oom.fuse_left _ _ _ _ _ _ q29 q77 (Int.negSucc 3) (Int.negSucc 3) rfl
                   have q859 := Oom.fuse_left _ _ _ _ _ _ q858 q76 (Int.ofNat 10001) (Int.ofNat 10001) rfl
                   have q860 := Oom.fuse_left _ _ _ _ _ _ q859 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q861 := Oom.fuse_left _ _ _ _ _ _ q860 q74 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q862 := Oom.fuse_right _ _ _ _ _ _ q861 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q863 := Oom.fuse_cancel _ _ _ _ _ _ q862 q773 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q864 := Oom.fuse_both _ _ _ _ _ _ q863 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q868 := fun (q852 : Oom.Miss false q853 → False) (q854 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q773 (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.ofNat 1) q75 (Oom.dot
                     (Int.ofNat 10001) q76 (Oom.dot (Int.negSucc 3) q77 Oom.dotZ)))))) → False) (q855 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.ofNat 1) q75
                     (Oom.dot (Int.ofNat 10001) q76 (Oom.dot (Int.negSucc 3) q77 Oom.dotZ))))))) => have q866 := (fun (q857 : Oom.Holds false q853) => have q865 := (Oom.fuse_pos _ _ _ _ _ _ q864 rfl rfl rfl false _ q855 q857 :);
                     (q854 q865 :) :); (Oom.pivot _ _ (fun (q856 : Oom.Miss false q853) => q852 q856) q866 :)
                   have q871 := fun (q869 : Oom.Miss false q853) => Oom.Laws.L_leRow _ _ bound (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q773 _ _ rfl) q869)
                   have q872 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.E * c.p))
                   have q873 := Oom.fuse_right _ _ _ _ _ _ q20 q77 (Int.negSucc 3) (Int.ofNat 4) rfl
                   have q874 := Oom.fuse_right _ _ _ _ _ _ q873 q76 (Int.ofNat 10001) (Int.negSucc 10000) rfl
                   have q875 := Oom.fuse_right _ _ _ _ _ _ q874 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q876 := Oom.fuse_right _ _ _ _ _ _ q875 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q877 := Oom.fuse_left _ _ _ _ _ _ q876 q470 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q878 := Oom.fuse_left _ _ _ _ _ _ q877 q332 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q773 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q881 := Oom.fuse_cancel _ _ _ _ _ _ q29 q77 (Int.ofNat 4) (Int.negSucc 3) rfl
                   have q882 := Oom.fuse_both _ _ _ _ _ _ q881 q76 (Int.negSucc 10000) (Int.ofNat 10000) (Int.negSucc 0) rfl
                   have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q885 := Oom.fuse_left _ _ _ _ _ _ q884 q470 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q332 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q888 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                   have q889 := Oom.fuse_right _ _ _ _ _ _ q20 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q890 := Oom.fuse_left _ _ _ _ _ _ q889 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 q470 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q893 := Oom.fuse_cancel _ _ _ _ _ _ q29 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q894 := Oom.fuse_cancel _ _ _ _ _ _ q893 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q895 := Oom.fuse_both _ _ _ _ _ _ q894 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q896 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                   have q897 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q76 Oom.dotZ)) :) q896
                   have q898 := Oom.fuse_pos _ _ _ _ _ _ q895 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q897
                   have q899 := Oom.fuse_neg _ _ _ _ _ _ q892 rfl rfl rfl false false q898
                   have q900 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q470 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q888 q899
                   have q901 := Oom.fuse_cancel _ _ _ _ _ _ q893 q470 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q903 := Oom.fuse_pos _ _ _ _ _ _ q902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q900)
                   have q904 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                   have q905 := Oom.fuse_right _ _ _ _ _ _ q873 q76 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                   have q906 := Oom.fuse_right _ _ _ _ _ _ q905 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q907 := Oom.fuse_right _ _ _ _ _ _ q906 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q908 := Oom.fuse_left _ _ _ _ _ _ q907 q363 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q332 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q911 := Oom.fuse_cancel _ _ _ _ _ _ q881 q76 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                   have q912 := Oom.fuse_cancel _ _ _ _ _ _ q911 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q914 := Oom.fuse_cancel _ _ _ _ _ _ q913 q363 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q918 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                   have q920 := fun (q916 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.ofNat 1) q375 (Oom.dot (Int.ofNat 1) q376 Oom.dotZ))))) (q917 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU q364)) => And.left q918 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q363 _ _ _ (@Oom.Order.step _ _ q376 q375 _ _ rfl) rfl) q916) q917
                   have q921 := Oom.fuse_left _ _ _ _ _ _ q906 q376 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q922 := Oom.fuse_right _ _ _ _ _ _ q921 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q923 := Oom.fuse_left _ _ _ _ _ _ q922 q375 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 q363 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q926 := Oom.fuse_left _ _ _ _ _ _ q911 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q927 := Oom.fuse_left _ _ _ _ _ _ q926 q376 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q928 := Oom.fuse_cancel _ _ _ _ _ _ q927 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q375 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q931 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                   have q932 := Oom.fuse_right _ _ _ _ _ _ q20 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q933 := Oom.fuse_left _ _ _ _ _ _ q932 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 q376 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q936 := Oom.fuse_cancel _ _ _ _ _ _ q29 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q937 := Oom.fuse_cancel _ _ _ _ _ _ q936 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q938 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q939 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                   have q940 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q75 Oom.dotZ)) :) q939
                   have q941 := Oom.fuse_pos _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q940
                   have q942 := Oom.fuse_neg _ _ _ _ _ _ q935 rfl rfl rfl false false q941
                   have q943 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q376 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q931 q942
                   have q944 := Oom.fuse_cancel _ _ _ _ _ _ q936 q376 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q946 := Oom.fuse_pos _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q943)
                   have q947 := Oom.fuse_right _ _ _ _ _ _ q905 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q948 := Oom.fuse_left _ _ _ _ _ _ q947 q411 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q949 := Oom.fuse_cancel _ _ _ _ _ _ q948 q375 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q954 := fun (q951 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q411 (Oom.dot (Int.negSucc 0) q420 (Oom.dot (Int.ofNat 1) q421 Oom.dotZ))))) (q952 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU q412)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q411 _ _ _ (@Oom.Order.step _ _ q421 q420 _ _ rfl) rfl) q951) q952
                   have q955 := Oom.fuse_left _ _ _ _ _ _ q947 q421 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q956 := Oom.fuse_left _ _ _ _ _ _ q955 q420 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 q411 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q959 := Oom.fuse_left _ _ _ _ _ _ q881 q76 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q960 := Oom.fuse_left _ _ _ _ _ _ q959 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q961 := Oom.fuse_left _ _ _ _ _ _ q960 q421 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q420 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q964 := Oom.fuse_cancel _ _ _ _ _ _ q29 q76 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                   have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 q421 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q970 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q410 * c.h))
                   have q972 := fun (q968 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q421 (Oom.dot (Int.ofNat 1) q441 (Oom.dot (Int.ofNat 1) (Oom.L q410) Oom.dotZ))))) (q969 : Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU q422)) => And.left q970 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q421 _ _ _ (@Oom.Order.step _ _ _ q441 _ _ rfl) rfl) q968) q969
                   have q973 := Oom.fuse_right _ _ _ _ _ _ q20 q76 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                   have q974 := Oom.fuse_right _ _ _ _ _ _ q973 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q975 := Oom.fuse_left _ _ _ _ _ _ q974 (Oom.L q410) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q976 := Oom.fuse_left _ _ _ _ _ _ q975 q441 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                   have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 q421 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q979 := Oom.fuse_left _ _ _ _ _ _ q964 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q980 := Oom.fuse_left _ _ _ _ _ _ q979 (Oom.L q410) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q981 := Oom.fuse_cancel _ _ _ _ _ _ q980 q441 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q982 := Oom.fuse_both _ _ _ _ _ _ q981 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q983 := Oom.fuse_cancel _ _ _ _ _ _ q29 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q984 := Oom.fuse_cancel _ _ _ _ _ _ q983 (Oom.L q410) (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q985 := Oom.fuse_both _ _ _ _ _ _ q984 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q986 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q410) (Oom.dot (Int.ofNat 1) q74 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q410))
                   have q987 := Oom.fuse_pos _ _ _ _ _ _ q985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q986
                   have q988 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                   have q989 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                   have q990 := Oom.fuse_right _ _ _ _ _ _ q468 q76 (Int.ofNat 10000) (Int.negSucc 0) rfl
                   have q991 := Oom.fuse_left _ _ _ _ _ _ q990 q470 (Int.ofNat 10000) (Int.ofNat 1) rfl
                   have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 q463 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q994 := Oom.fuse_neg _ _ _ _ _ _ q993 rfl rfl rfl false false q903
                   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q973 q463 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                   have q997 := Oom.fuse_pos _ _ _ _ _ _ q539 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q4 _ q547 (@Eq.refl Bool true)
                     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196) q238) q253
                   have q998 := Oom.fuse_neg _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q997
                   have q999 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q463 (Oom.dot (Int.ofNat 10000) q470 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU q464)) _ q989 q994 q998
                   have q1000 := Oom.fuse_cancel _ _ _ _ _ _ q964 q463 (Int.ofNat 1) (Int.negSucc 0) rfl
                   have q1001 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                   have q1002 := Oom.fuse_pos _ _ _ _ _ _ q1001 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q999)
                   have q1003 := Oom.fuse_left _ _ _ _ _ _ q973 q463 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q441 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1006 := Oom.fuse_neg _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1002
                   have q1007 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q441 (Oom.dot (Int.ofNat 1) q463 Oom.dotZ)))) _ q988 q1006
                   have q1008 := Oom.fuse_pos _ _ _ _ _ _ q982 rfl rfl rfl true _ q987 (Oom.FM.Forward.toHolds _ _ q1007)
                   have q1009 := Oom.fuse_neg _ _ _ _ _ _ q978 rfl rfl rfl false false q1008
                   have q1010 := Oom.fuse_left _ _ _ _ _ _ q29 q76 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                   have q1011 := Oom.fuse_right _ _ _ _ _ _ q1010 q75 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                   have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1014 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                   have q1015 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                   have q1016 := Oom.fuse_right _ _ _ _ _ _ q1014 q3 (Int.negSucc 999999999999999999999999999999999999)
                     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) q1015
                   have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q1016 q77 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1019 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000)
                     (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1021 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q1022 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1021
                   have q1023 := Oom.fuse_pos _ _ _ _ _ _ q1022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196
                   have q1024 := Oom.fuse_pos _ _ _ _ _ _ q1018 rfl rfl rfl true _ q1023 q238
                   have q1025 := Oom.fuse_right _ _ _ _ _ _ q677 q77 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) rfl
                   have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1025 q76 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1028 := Oom.fuse_pos _ _ _ _ _ _ q1027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1024 q253
                   have q1029 := Oom.fuse_both _ _ _ _ _ _ q504 q76 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                   have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q75 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1032 := Oom.fuse_pos _ _ _ _ _ _ q1031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1028 q291
                   have q1033 := Oom.fuse_pos _ _ _ _ _ _ q1013 rfl rfl rfl true _ q1032 q306
                   have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q974 q421 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1036 := Oom.fuse_neg _ _ _ _ _ _ q1035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1033
                   have q1037 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q972 q1009 q1036)
                   have q1038 := Oom.fuse_pos _ _ _ _ _ _ q967 rfl rfl rfl true _ Oom.miss_zero q1037
                   have q1039 := Oom.fuse_pos _ _ _ _ _ _ q963 rfl rfl rfl true _ q1038 (Oom.FM.Forward.toHolds _ _ q621)
                   have q1040 := Oom.fuse_neg _ _ _ _ _ _ q958 rfl rfl rfl false false q1039
                   have q1041 := Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ _ _ q686 (@Eq.refl Bool true)
                     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q4 _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196) q238) q253) q291
                   have q1042 := Oom.fuse_pos _ _ _ _ _ _ q672 rfl rfl rfl true _ q1041 q306
                   have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q947 q411 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1045 := Oom.fuse_neg _ _ _ _ _ _ q1044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1042
                   have q1046 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q954 q1040 q1045)
                   have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q911 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q411 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1050 := Oom.fuse_pos _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1046
                   have q1051 := Oom.fuse_neg _ _ _ _ _ _ q950 rfl rfl rfl false false q1050
                   have q1052 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q375 (Oom.dot (Int.ofNat 1) q411 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (Scale.P_eq c))) q1051
                   have q1053 := Oom.fuse_pos _ _ _ _ _ _ q930 rfl rfl rfl true _ q946 (Oom.FM.Forward.toHolds _ _ q1052)
                   have q1054 := Oom.fuse_neg _ _ _ _ _ _ q925 rfl rfl rfl false false q1053
                   have q1055 := Oom.fuse_pos _ _ _ _ _ _ q808 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ q820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true)
                     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q4 _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196) q238) q253) q291
                   have q1056 := Oom.fuse_pos _ _ _ _ _ _ q825 rfl rfl rfl true _ q1055 q306
                   have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q907 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1059 := Oom.fuse_neg _ _ _ _ _ _ q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1056
                   have q1060 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q920 q1054 q1059)
                   have q1061 := Oom.fuse_pos _ _ _ _ _ _ q915 rfl rfl rfl true _ Oom.miss_zero q1060
                   have q1062 := Oom.fuse_neg _ _ _ _ _ _ q910 rfl rfl rfl false false q1061
                   have q1063 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q332 (Oom.dot (Int.ofNat 1) q363 Oom.dotZ)))) _ q904 q1062
                   have q1064 := Oom.fuse_pos _ _ _ _ _ _ q887 rfl rfl rfl true _ q903 (Oom.FM.Forward.toHolds _ _ q1063)
                   have q1065 := Oom.fuse_neg _ _ _ _ _ _ q880 rfl rfl rfl false false q1064
                   have q1066 := Oom.fuse_left _ _ _ _ _ _ q668 q76 (Int.negSucc 10000) (Int.negSucc 10000) rfl
                   have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 q75 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                   have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1070 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010001) (Int.ofNat 1)
                   have q1071 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000999999999999999995)
                   have q1072 := Oom.fuse_both _ _ _ _ _ _ q1070 q77 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000010000999999999999999995) q1071
                   have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q76 (Int.negSucc 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1075 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000999999999999999996) (Int.ofNat 1)
                   have q1076 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000999999999999999995999999999999999999999999999999999999)
                   have q1077 := Oom.fuse_right _ _ _ _ _ _ q1075 q3 (Int.negSucc 999999999999999999999999999999999999)
                     (Int.negSucc 1000000000000000001000000000000000000000000000000010000999999999999999995999999999999999999999999999999999999) q1076
                   have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q77 (Int.negSucc 1000000000000000001000000000000000000000000000000010000999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1080 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000999999999999999996000000000000000000000000000000000000)
                     (Int.ofNat 1000000000000000001000000000000000000000000000000010000999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                   have q1081 := Oom.fuse_cancel _ _ _ _ _ _ q1080 q3 (Int.negSucc 1000000000000000001000000000000000000000000000000010000999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1082 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                   have q1083 := Oom.fuse_both _ _ _ _ _ _ q1081 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1082
                   have q1084 := Oom.fuse_pos _ _ _ _ _ _ q1083 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q196
                   have q1085 := Oom.fuse_pos _ _ _ _ _ _ q1079 rfl rfl rfl true _ q1084 q238
                   have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1074 rfl rfl rfl true _ q1085 q253
                   have q1087 := Oom.fuse_both _ _ _ _ _ _ q805 q76 (Int.negSucc 10000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000010000) rfl
                   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q75 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                   have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1086 q291
                   have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1069 rfl rfl rfl true _ q1090 q306
                   have q1092 := Oom.fuse_cancel _ _ _ _ _ _ q876 q773 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q1093 := Oom.fuse_both _ _ _ _ _ _ q1092 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                   have q1094 := Oom.fuse_neg _ _ _ _ _ _ q1093 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1091
                   have q1095 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q773 (Oom.dot (Int.ofNat 1) q332 (Oom.dot (Int.ofNat 1) q470 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                     (Int.negSucc 0) Oom.dotU q774)) _ (And.left q872) q1065 q1094
                   have q1098 := fun (q1 : Nat.lt (c.E * c.p) (budget c x)) => have q776 := (fun (q772 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 q774))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q773 q96 _ q774 rfl) q772) :); have q851 := (Oom.combine _ _ _ q113 q771 (Oom.FM.Forward.lift1 _ _ q776 q850) :); have q1096 := (Oom.combine _ _ _ q94 q851
                     (Oom.combine _ _ _ q868 q871 q1095) :); (Oom.combine _ _ _ q15 (Oom.FM.Forward.lift1 _ _ q19 q72) q1096 :)
                   exact Nat.le_of_not_gt q1098)
      low := by unfold risk; (set_option backward.isDefEq.respectTransparency false in
                              let q2 := budget c x
                              let q3 := low c.r * (q2 + 1)
                              let q4 := (rates m.shape.market + 1) * (2 * x)
                              let q5 := x + q4
                              let q6 := Turn.goal c x + q5
                              have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9990999999999999999999999999999999999999999999999999999995)
                              have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q14 := @Eq.refl ℤ (Int.negSucc 9990999999999999999999999999999999999999999999999999999994)
                              have q15 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 9990999999999999999999999999999999999999999999999999999994) (Int.negSucc 0) q14
                              have q18 := fun (q7 : Oom.Miss true (Oom.dot (Int.negSucc 9990999999999999999999999999999999999999999999999999999994) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q8 : Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) => have q10 := (fun (q9 : Oom.Miss true (Oom.dot (Int.negSucc 9990999999999999999999999999999999999999999999999999999994) Oom.dotU
                                (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q7 q9 :); have q17 := (fun (q11 : Oom.Holds true (Oom.dot (Int.negSucc 9990999999999999999999999999999999999999999999999999999994) Oom.dotU (Oom.dot
                                (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q11 :);
                                (q8 q16 :) :); (Oom.pivot _ _ q10 q17 :)
                              let q20 := Oom.V c.M
                              let q21 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)
                              have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2497750000000000000000000000000000000000) (Int.ofNat 2497749999999999999999999999999999999999999999999999999999)
                              have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.negSucc 2497749999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q28 := @Eq.refl ℤ (Int.negSucc 2497749999999999999999999999999999999999999999999999999998)
                              have q29 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q28
                              have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000002995500000000000000000000000000000000000)
                                (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000002995499999999999999999999999999999999999999999999999999999)
                              have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q20 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000002995499999999999999999999999999999999999)
                                (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q33 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000002995499999999999999999999999999999999999999999999999999998)
                              have q34 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q33
                              have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9991000000000000000000000000000000000000) (Int.ofNat 1)
                              have q37 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q20 (Int.negSucc 9990999999999999999999999999999999999999) (Int.ofNat 1) rfl
                              have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 5) (Int.negSucc 999999999999999999) (Int.negSucc 9990999999999999999999999999999999999999999999999999999994) rfl
                              have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 599000000000000000000000000000000000000) (Int.ofNat 598999999999999999999999999999999999999999999999999999999)
                              have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q20 (Int.negSucc 598999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q43 := @Eq.refl ℤ (Int.negSucc 598999999999999999999999999999999999999999999999999999998)
                              have q44 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q43
                              have q46 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9990999999999999999999999999999999999999) (Int.ofNat 9990999999999999999999999999999999999998999999999999999995)
                              have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q20 (Int.negSucc 9990999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q48 := @Eq.refl ℤ (Int.negSucc 9990999999999999999999999999999999999998999999999999999994)
                              have q49 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 5) (Int.negSucc 999999999999999999) (Int.negSucc 0) q48
                              have q53 := fun (q19 : Oom.Miss false q21 → False) (q22 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2497749999999999999999999999999999999999) q20 Oom.dotZ)) → Oom.Miss true (Oom.dot
                                (Int.ofNat 1) Oom.dotU (Oom.dot
                                (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000002995499999999999999999999999999999999999) q20 Oom.dotZ)) → Oom.Miss true (Oom.dot
                                (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 9990999999999999999999999999999999999999) q20 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                (Int.negSucc 598999999999999999999999999999999999999) q20 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 9990999999999999999999999999999999999998) q20 Oom.dotZ)) → False)
                                (q23 : Oom.Miss true (Oom.dot (Int.negSucc 9990999999999999999999999999999999999999999999999999999994) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q51 := (fun (q25 : Oom.Holds false q21) =>
                                have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); have q35 := (Oom.fuse_pos _ _ _ _ _ _ q34
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); have q40 := (Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl true _ q23 q25 :);
                                have q45 := (Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); have q50 := (Oom.fuse_pos _ _ _ _ _ _ q49
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); (q22 q30 q35 q40 q45 q50 :) :);
                                (Oom.pivot _ _ (fun (q24 : Oom.Miss false q21) => q19 q24) q51 :)
                              have q56 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) q54)
                              have q57 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q58 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                              have q61 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                              have q62 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q61)
                              have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                              have q66 := Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q62
                              have q67 := Oom.fuse_neg _ _ _ _ _ _ q60 rfl rfl rfl false false q66
                              let q69 := Oom.V c.R
                              let q70 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q20 Oom.dotZ))
                              let q72 := Oom.dot (Int.negSucc 9990) q69 Oom.dotZ
                              let q73 := Oom.dot (Int.ofNat 4) Oom.dotU q72
                              let q74 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 9990) q69 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
                              let q75 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 598) q69 Oom.dotZ)
                              let q76 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 9990) q69 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ))
                              have q84 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9991) (Int.ofNat 4)
                              have q85 := Oom.fuse_right _ _ _ _ _ _ q84 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 2497749999999999999999999999999999999999) rfl
                              have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q69 (Int.negSucc 9990) (Int.ofNat 1) rfl
                              have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 4))
                              have q89 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000005991) (Int.ofNat 2)
                              have q90 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000005990999999999999999999999999999999999999)
                              have q91 := Oom.fuse_right _ _ _ _ _ _ q89 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000002995499999999999999999999999999999999999) q90
                              have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q69 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000005990) (Int.ofNat 1) (@Eq.refl ℤ
                                (Int.ofNat 0))
                              have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 2))
                              have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9991) (Int.ofNat 1)
                              have q96 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q97 := Oom.fuse_right _ _ _ _ _ _ q96 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9990999999999999999999999999999999999999) rfl
                              have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q69 (Int.negSucc 9990) (Int.ofNat 1) rfl
                              have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                              have q101 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 599) (Int.ofNat 1)
                              have q102 := Oom.fuse_right _ _ _ _ _ _ q101 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 598999999999999999999999999999999999999) rfl
                              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q69 (Int.negSucc 598) (Int.ofNat 1) rfl
                              have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q106 := Oom.fuse_both _ _ _ _ _ _ q95 q20 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9990999999999999999999999999999999999998) rfl
                              have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q69 (Int.negSucc 9990) (Int.ofNat 1) rfl
                              have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                              have q112 := fun (q68 : Oom.Miss false q70 → False) (q71 : Oom.Miss true q73 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000005990) q69 Oom.dotZ)) → Oom.Miss true q74 → Oom.Miss true q75 → Oom.Miss true q76 → False)
                                (q77 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2497749999999999999999999999999999999999) q20 Oom.dotZ))) (q78 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000002995499999999999999999999999999999999999) q20 Oom.dotZ))) (q79 : Oom.Miss true (Oom.dot
                                (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 9990999999999999999999999999999999999999) q20 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q80 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                (Int.negSucc 598999999999999999999999999999999999999) q20 Oom.dotZ))) (q81 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 9990999999999999999999999999999999999998) q20 Oom.dotZ))) =>
                                have q110 := (fun (q83 : Oom.Holds false q70) => have q88 := (Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl true _ q77 q83 :); have q94 := (Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ q78 q83 :);
                                have q100 := (Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ q79 q83 :); have q105 := (Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ q80 q83 :); have q109 := (Oom.fuse_pos _ _ _ _ _ _ q108
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q81 q83 :); (q71 q88 q94 q100 q105 q109 :) :); (Oom.pivot _ _ (fun (q82 : Oom.Miss false q70) => q68 q82) q110 :)
                              let q114 := Oom.V (shield 1000000000000000000 * c.R0)
                              have q116 := fun (q113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 0) q114 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q114 q69 _ _ rfl) q113)
                              have q117 := Oom.fuse_right _ _ _ _ _ _ q57 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                              have q118 := Oom.fuse_left _ _ _ _ _ _ q117 q114 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q69 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                              have q122 := Oom.fuse_right _ _ _ _ _ _ q121 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q123 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q114 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q128 := fun (q126 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q126)
                              have q129 := Oom.fuse_right _ _ _ _ _ _ q57 q20 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q130 := Oom.fuse_left _ _ _ _ _ _ q129 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q133 := Oom.fuse_cancel _ _ _ _ _ _ q63 q20 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                              have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q136 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q20 Oom.dotZ)))
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                              have q137 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
                              have q138 := Oom.fuse_neg _ _ _ _ _ _ q132 rfl rfl rfl false false q137
                              have q139 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q128 q138)
                              have q140 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q139
                              have q143 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false q142
                              have q144 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q114 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q143
                              have q145 := Oom.fuse_cancel _ _ _ _ _ _ q63 q20 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                              have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q144)
                              have q149 := Oom.fuse_neg _ _ _ _ _ _ q120 rfl rfl rfl false false q148
                              let q151 := Oom.V c.S
                              let q152 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q151 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q69 Oom.dotZ))
                              have q161 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                              have q162 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000005990)
                              have q163 := Oom.fuse_both _ _ _ _ _ _ q161 q69 (Int.negSucc 5990) (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000005990) q162
                              have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q151 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                              have q169 := fun (q150 : Oom.Miss false q152 → False) (q153 : Oom.Miss true q73 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q151 (Oom.dot (Int.negSucc 5990) q69 Oom.dotZ))) → Oom.Miss true q74 → Oom.Miss true q75 → Oom.Miss true q76 → False)
                                (q154 : Oom.Miss true q73) (q155 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000005990) q69 Oom.dotZ))) (q156 : Oom.Miss true q74) (q157 : Oom.Miss true q75)
                                (q158 : Oom.Miss true q76) => have q167 := (fun (q160 : Oom.Holds false q152) => have q166 := (Oom.fuse_pos _ _ _ _ _ _ q165 rfl rfl rfl true _ q155 q160 :); (q153 q154 q166 q156 q157 q158 :) :);
                                (Oom.pivot _ _ (fun (q159 : Oom.Miss false q152) => q150 q159) q167 :)
                              let q171 := Oom.V (shield 1000000000000000000 * c.dS)
                              have q173 := fun (q170 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q151 (Oom.dot (Int.negSucc 0) q171 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q171 q151 _ _ rfl) q170)
                              have q174 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                              have q175 := Oom.fuse_left _ _ _ _ _ _ q174 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q151 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q178 := Oom.fuse_right _ _ _ _ _ _ q121 q69 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q179 := Oom.fuse_left _ _ _ _ _ _ q178 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q171 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q184 := fun (q182 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q182)
                              have q185 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q186 := Oom.fuse_left _ _ _ _ _ _ q185 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q189 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                              have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q192 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q69 Oom.dotZ)))
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                              have q193 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q192
                              have q194 := Oom.fuse_neg _ _ _ _ _ _ q188 rfl rfl rfl false false q193
                              have q195 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q184 q194)
                              have q196 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q195
                              have q199 := Oom.fuse_neg _ _ _ _ _ _ q181 rfl rfl rfl false false q198
                              have q200 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q171 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q199
                              have q201 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                              have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q171 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q200)
                              have q205 := Oom.fuse_neg _ _ _ _ _ _ q177 rfl rfl rfl false false q204
                              let q207 := Oom.V c.dp
                              let q208 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q207 (Oom.dot (Int.negSucc 999999999999999999) q151 Oom.dotZ))
                              let q210 := Oom.dot (Int.ofNat 4) q151 (Oom.dot (Int.negSucc 5990) q69 Oom.dotZ)
                              have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                              have q219 := Oom.fuse_left _ _ _ _ _ _ q218 q69 (Int.negSucc 5990) (Int.negSucc 5990) (@Eq.refl ℤ (Int.negSucc 5990))
                              have q220 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                              have q221 := Oom.fuse_both _ _ _ _ _ _ q219 q151 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q220
                              have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q207 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                              have q227 := fun (q206 : Oom.Miss false q208 → False) (q209 : Oom.Miss true q73 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q207 q210)) → Oom.Miss true q74 → Oom.Miss true q75 → Oom.Miss true q76 → False) (q211 : Oom.Miss true q73) (q212 : Oom.Miss true (Oom.dot
                                (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q151 (Oom.dot (Int.negSucc 5990) q69 Oom.dotZ)))) (q213 : Oom.Miss true q74)
                                (q214 : Oom.Miss true q75) (q215 : Oom.Miss true q76) => have q225 := (fun (q217 : Oom.Holds false q208) => have q224 := (Oom.fuse_pos _ _ _ _ _ _ q223 rfl rfl rfl true _ q212 q217 :);
                                (q209 q211 q224 q213 q214 q215 :) :); (Oom.pivot _ _ (fun (q216 : Oom.Miss false q208) => q206 q216) q225 :)
                              have q230 := fun (q228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q207 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q207 _ _ rfl) q228)
                              have q231 := Oom.fuse_right _ _ _ _ _ _ q57 q151 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q232 := Oom.fuse_left _ _ _ _ _ _ q231 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q207 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q235 := Oom.fuse_cancel _ _ _ _ _ _ q63 q151 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                              have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q238 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q151 Oom.dotZ)))
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                              have q239 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q238
                              have q240 := Oom.fuse_neg _ _ _ _ _ _ q234 rfl rfl rfl false false q239
                              let q242 := Oom.V c.dT
                              let q243 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q207 Oom.dotZ))
                              let q245 := Oom.dot (Int.negSucc 9999) q207 q210
                              have q253 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                              have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q69 (Int.negSucc 5990) (Int.negSucc 5990) rfl
                              have q255 := Oom.fuse_left _ _ _ _ _ _ q254 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q256 := Oom.fuse_both _ _ _ _ _ _ q255 q207 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                              have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q242 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                              have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                              have q262 := fun (q241 : Oom.Miss false q243 → False) (q244 : Oom.Miss true q73 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                (Int.negSucc 1000000000000000000) q242 q245)) → Oom.Miss true q74 → Oom.Miss true q75 → Oom.Miss true q76 → False) (q246 : Oom.Miss true q73) (q247 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q207 q210))) (q248 : Oom.Miss true q74) (q249 : Oom.Miss true q75) (q250 : Oom.Miss true q76) => have q260 := (fun
                                (q252 : Oom.Holds false q243) => have q259 := (Oom.fuse_pos _ _ _ _ _ _ q258 rfl rfl rfl true _ q247 q252 :); (q244 q246 q259 q248 q249 q250 :) :);
                                (Oom.pivot _ _ (fun (q251 : Oom.Miss false q243) => q241 q251) q260 :)
                              let q264 := Oom.V (shield 1000000000000000000 * c.dJ)
                              have q266 := fun (q263 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.negSucc 0) q264 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q264 q242 _ _ rfl) q263)
                              have q267 := Oom.fuse_right _ _ _ _ _ _ q57 q207 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                              have q268 := Oom.fuse_left _ _ _ _ _ _ q267 q264 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q242 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q271 := Oom.fuse_right _ _ _ _ _ _ q121 q207 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q272 := Oom.fuse_left _ _ _ _ _ _ q271 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q264 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q277 := fun (q275 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q275)
                              have q278 := Oom.fuse_right _ _ _ _ _ _ q57 q207 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q279 := Oom.fuse_left _ _ _ _ _ _ q278 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q282 := Oom.fuse_cancel _ _ _ _ _ _ q63 q207 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                              have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q285 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q207 Oom.dotZ)))
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                              have q286 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q285
                              have q287 := Oom.fuse_neg _ _ _ _ _ _ q281 rfl rfl rfl false false q286
                              have q288 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q277 q287)
                              have q289 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q288
                              have q292 := Oom.fuse_neg _ _ _ _ _ _ q274 rfl rfl rfl false false q291
                              have q293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q264 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q292
                              have q294 := Oom.fuse_cancel _ _ _ _ _ _ q63 q207 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                              have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q264 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q293)
                              have q298 := Oom.fuse_neg _ _ _ _ _ _ q270 rfl rfl rfl false false q297
                              let q300 := Oom.V c.h
                              let q301 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q300 (Oom.dot (Int.negSucc 999999999999999999) q242 Oom.dotZ))
                              let q303 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.negSucc 0) q242 q245))
                              have q311 := Oom.fuse_left _ _ _ _ _ _ q63 q69 (Int.negSucc 5990) (Int.negSucc 5990) rfl
                              have q312 := Oom.fuse_left _ _ _ _ _ _ q311 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q313 := Oom.fuse_left _ _ _ _ _ _ q312 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q314 := Oom.fuse_both _ _ _ _ _ _ q313 q242 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                              have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                              have q320 := fun (q299 : Oom.Miss false q301 → False) (q302 : Oom.Miss true q73 → Oom.Miss true q303 → Oom.Miss true q74 → Oom.Miss true q75 → Oom.Miss true q76 → False) (q304 : Oom.Miss true q73)
                                (q305 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q242 q245))) (q306 : Oom.Miss true q74) (q307 : Oom.Miss true q75) (q308 : Oom.Miss true q76) =>
                                have q318 := (fun (q310 : Oom.Holds false q301) => have q317 := (Oom.fuse_pos _ _ _ _ _ _ q316 rfl rfl rfl true _ q305 q310 :); (q302 q304 q317 q306 q307 q308 :) :);
                                (Oom.pivot _ _ (fun (q309 : Oom.Miss false q301) => q299 q309) q318 :)
                              have q323 := fun (q321 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q300 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q300 _ _ rfl) q321)
                              have q324 := Oom.fuse_right _ _ _ _ _ _ q57 q242 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                              have q325 := Oom.fuse_left _ _ _ _ _ _ q324 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q300 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q328 := Oom.fuse_cancel _ _ _ _ _ _ q63 q242 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                              have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q331 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q242 Oom.dotZ)))
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                              have q332 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q331
                              have q333 := Oom.fuse_neg _ _ _ _ _ _ q327 rfl rfl rfl false false q332
                              let q335 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.M) q72)
                              have q345 := Oom.fuse_left _ _ _ _ _ _ q63 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q346 := Oom.fuse_right _ _ _ _ _ _ q345 q69 (Int.negSucc 9990) (Int.negSucc 9990) rfl
                              have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                              have q351 := fun (q334 : Oom.Miss true q73 → Oom.Miss true q303 → Oom.Miss true q74 → Oom.Miss true q75 → Oom.Miss true q335 → False) (q336 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q20 Oom.dotZ))) → False) (q337 : Oom.Miss true q73) (q338 : Oom.Miss true q303) (q339 : Oom.Miss true q74) (q340 : Oom.Miss true q75)
                                (q341 : Oom.Miss true q76) => have q343 := (fun (q342 : Oom.Miss true q335) => q334 q337 q338 q339 q340 q342 :); have q350 := (fun (q344 : Oom.Holds true q335) =>
                                have q349 := (Oom.fuse_pos _ _ _ _ _ _ q348 rfl rfl rfl false _ q341 q344 :); (q336 q349 :) :); (Oom.pivot _ _ q343 q350 :)
                              let q353 := Oom.L (rates m.shape.market)
                              let q354 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q353 q72)
                              have q364 := Oom.fuse_right _ _ _ _ _ _ q63 q69 (Int.negSucc 9990) (Int.negSucc 9990) rfl
                              have q365 := Oom.fuse_left _ _ _ _ _ _ q364 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q353 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                              have q370 := fun (q352 : Oom.Miss true q73 → Oom.Miss true q303 → Oom.Miss true q354 → Oom.Miss true q74 → Oom.Miss true q75 → False) (q355 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                (Int.negSucc 0) q353 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ))) → False) (q356 : Oom.Miss true q73) (q357 : Oom.Miss true q303) (q358 : Oom.Miss true q74) (q359 : Oom.Miss true q75)
                                (q360 : Oom.Miss true q335) => have q362 := (fun (q361 : Oom.Miss true q354) => q352 q356 q357 q361 q358 q359 :); have q369 := (fun (q363 : Oom.Holds true q354) =>
                                have q368 := (Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl false _ q360 q363 :); (q355 q368 :) :); (Oom.pivot _ _ q362 q369 :)
                              let q372 := Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.negSucc 0) q242 (Oom.dot (Int.negSucc 9999) q207 (Oom.dot (Int.ofNat 4) q151 (Oom.dot (Int.ofNat 4000) q69 Oom.dotZ))))
                              let q373 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) q372)
                              let q375 := Oom.dot (Int.negSucc 0) (Oom.L x) q72
                              let q376 := Oom.dot (Int.ofNat 2) Oom.dotU q375
                              have q384 := Oom.fuse_both _ _ _ _ _ _ q63 q69 (Int.negSucc 9990) (Int.ofNat 4000) (Int.negSucc 5990) rfl
                              have q385 := Oom.fuse_right _ _ _ _ _ _ q384 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q386 := Oom.fuse_right _ _ _ _ _ _ q385 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q387 := Oom.fuse_right _ _ _ _ _ _ q386 q242 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q388 := Oom.fuse_right _ _ _ _ _ _ q387 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                              have q392 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                              have q393 := Oom.fuse_both _ _ _ _ _ _ q392 q69 (Int.negSucc 9989) (Int.ofNat 4000) (Int.negSucc 598) rfl
                              have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 q151 (Int.negSucc 3) (Int.ofNat 4) rfl
                              have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 q207 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q242 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 1) rfl
                              have q403 := fun (q371 : Oom.Miss false q373 → False) (q374 : Oom.Miss true q73 → Oom.Miss true q376 → Oom.Miss true q354 → Oom.Miss true q74 → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q300 (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.ofNat 10000) q207 (Oom.dot (Int.negSucc 3) q151 (Oom.dot (Int.negSucc 9989) q69 Oom.dotZ))))))) → False)
                                (q377 : Oom.Miss true q73) (q378 : Oom.Miss true q303) (q379 : Oom.Miss true q354) (q380 : Oom.Miss true q74) (q381 : Oom.Miss true q75) => have q401 := (fun (q383 : Oom.Holds false q373) =>
                                have q391 := (Oom.fuse_pos _ _ _ _ _ _ q390 rfl rfl rfl true _ q378 q383 :); have q400 := (Oom.fuse_pos _ _ _ _ _ _ q399 rfl rfl rfl true _ q381 q383 :); (q374 q377 q391 q379 q380 q400 :) :);
                                (Oom.pivot _ _ (fun (q382 : Oom.Miss false q373) => q371 q382) q401 :)
                              have q406 := fun (q404 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.negSucc 0) (Oom.L (target c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ lo
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q404)
                              have q407 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.ofNat 4000) (Int.negSucc 3999) rfl
                              have q408 := Oom.fuse_right _ _ _ _ _ _ q407 q151 (Int.ofNat 4) (Int.negSucc 3) rfl
                              have q409 := Oom.fuse_right _ _ _ _ _ _ q408 q207 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                              have q410 := Oom.fuse_right _ _ _ _ _ _ q409 q242 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q411 := Oom.fuse_right _ _ _ _ _ _ q410 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q412 := Oom.fuse_left _ _ _ _ _ _ q411 (Oom.L (target c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q415 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.negSucc 3999) (Int.ofNat 4000) rfl
                              have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q151 (Int.negSucc 3) (Int.ofNat 4) rfl
                              have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q207 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q242 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 (Oom.L (target c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              let q423 := Oom.L (c.E / c.r ^ shield 4000)
                              have q425 := fun (q422 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (target c)) (Oom.dot (Int.negSucc 0) q423 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q423 _ _ _ rfl) q422)
                              let q427 := Oom.L (c.r ^ shield 4000)
                              let q428 := Oom.L c.E
                              let q430 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q427 Oom.dotZ)
                              have q431 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                              have q432 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q431)
                              have q433 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q431)
                              have q434 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q433)
                              have q435 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q431)
                              have q436 := Binary.div (Binary.mul (Binary.pow c.h q431) q434) (Binary.pow 4 q435)
                              have q437 := Binary.mul q432 (Oom.binary_eq _ _ (Scale.P_eq c) q436)
                              have q438 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q431)
                              have q440 := fun (q426 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q423 (Oom.dot (Int.ofNat 1) q427 (Oom.dot (Int.negSucc 0) q428 Oom.dotZ))))) (q429 : Oom.Miss false q430) =>
                                Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q437) (Binary.pow (shield 4000) q438) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q423 _ _ _
                                (@Oom.Order.step _ _ q428 q427 _ _ rfl) rfl) q426) q429
                              have q441 := Oom.fuse_left _ _ _ _ _ _ q411 q428 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q442 := Oom.fuse_left _ _ _ _ _ _ q441 q427 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q423 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q445 := Oom.fuse_left _ _ _ _ _ _ q415 q151 (Int.negSucc 3) (Int.negSucc 3) rfl
                              have q446 := Oom.fuse_left _ _ _ _ _ _ q445 q207 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                              have q447 := Oom.fuse_left _ _ _ _ _ _ q446 q242 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q448 := Oom.fuse_left _ _ _ _ _ _ q447 q300 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q449 := Oom.fuse_left _ _ _ _ _ _ q448 q428 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q427 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q452 := Oom.fuse_cancel _ _ _ _ _ _ q63 q151 (Int.negSucc 3) (Int.ofNat 4) rfl
                              have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q207 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q242 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q300 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q428 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              let q459 := Oom.L (c.T * c.P)
                              let q460 := Oom.dot (Int.negSucc 0) q459 Oom.dotZ
                              have q462 := fun (q458 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q428 q460))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q459 q428 _ q460 rfl) q458)
                              have q463 := Oom.fuse_right _ _ _ _ _ _ q57 q151 (Int.ofNat 4) (Int.negSucc 3) rfl
                              have q464 := Oom.fuse_right _ _ _ _ _ _ q463 q207 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                              have q465 := Oom.fuse_right _ _ _ _ _ _ q464 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q466 := Oom.fuse_right _ _ _ _ _ _ q465 q300 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q467 := Oom.fuse_left _ _ _ _ _ _ q466 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q428 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              let q471 := Oom.L c.P
                              let q472 := Oom.L c.T
                              have q476 := fun (q470 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q459 (Oom.dot (Int.negSucc 0) q471 (Oom.dot (Int.negSucc 0) q472 Oom.dotZ))))) (q473 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q472 Oom.dotZ))) (q474 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q459 _ _ _ (@Oom.Order.step _ _ q472 q471 _ _ rfl) rfl) q470) q473 q474
                              have q477 := Oom.fuse_left _ _ _ _ _ _ q465 q472 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q478 := Oom.fuse_right _ _ _ _ _ _ q477 q300 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q479 := Oom.fuse_left _ _ _ _ _ _ q478 q471 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q459 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q482 := Oom.fuse_left _ _ _ _ _ _ q453 q242 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q483 := Oom.fuse_left _ _ _ _ _ _ q482 q472 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q484 := Oom.fuse_cancel _ _ _ _ _ _ q483 q300 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 q471 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q489 := fun (q487 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q472 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q472 _ _ rfl) q487)
                              have q490 := Oom.fuse_right _ _ _ _ _ _ q57 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q491 := Oom.fuse_left _ _ _ _ _ _ q490 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q472 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q494 := Oom.fuse_cancel _ _ _ _ _ _ q63 q242 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q497 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                              have q498 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q242 Oom.dotZ)) :) q497
                              have q499 := Oom.fuse_pos _ _ _ _ _ _ q496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q498
                              have q500 := Oom.fuse_neg _ _ _ _ _ _ q493 rfl rfl rfl false false q499
                              have q501 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q489 q500)
                              have q502 := Oom.fuse_cancel _ _ _ _ _ _ q494 q472 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q504 := Oom.fuse_pos _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q501
                              let q506 := 2 ^ c.h
                              let q507 := Oom.L (q506 * c.h / c.s ^ 4)
                              let q508 := Oom.dot (Int.negSucc 0) q507 Oom.dotZ
                              have q510 := fun (q505 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q471 q508))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q507 q471 _ q508 rfl) q505)
                              have q511 := Oom.fuse_right _ _ _ _ _ _ q464 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q507 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q471 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              let q516 := Oom.L (c.s ^ 4)
                              let q517 := Oom.L (q506 * c.h)
                              let q518 := Oom.dot (Int.negSucc 0) q517 Oom.dotZ
                              let q520 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q516 Oom.dotZ)
                              have q522 := fun (q515 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q507 (Oom.dot (Int.ofNat 1) q516 q518)))) (q519 : Oom.Miss false q520) => Oom.Laws.L_div_exact _ _ _ rfl
                                (Binary.mul (Binary.pow c.h q431) q434) (Binary.pow 4 q435) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q507 _ _ _ (@Oom.Order.step _ _ q517 q516 _ q518 rfl) rfl) q515) q519
                              have q523 := Oom.fuse_left _ _ _ _ _ _ q511 q517 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q524 := Oom.fuse_left _ _ _ _ _ _ q523 q516 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 q507 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q527 := Oom.fuse_left _ _ _ _ _ _ q452 q207 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                              have q528 := Oom.fuse_left _ _ _ _ _ _ q527 q300 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q529 := Oom.fuse_left _ _ _ _ _ _ q528 q517 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q516 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q532 := Oom.fuse_cancel _ _ _ _ _ _ q63 q207 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q517 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              let q537 := Oom.L c.h
                              let q538 := Oom.dot (Int.negSucc 0) (Oom.L q506) Oom.dotZ
                              have q542 := fun (q536 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q517 (Oom.dot (Int.negSucc 0) q537 q538)))) (q539 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q538))
                                (q540 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q537 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q517 _ _ _
                                (@Oom.Order.step _ _ _ q537 _ q538 rfl) rfl) q536) q539 q540
                              have q543 := Oom.fuse_right _ _ _ _ _ _ q57 q207 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                              have q544 := Oom.fuse_right _ _ _ _ _ _ q543 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q545 := Oom.fuse_left _ _ _ _ _ _ q544 (Oom.L q506) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q546 := Oom.fuse_left _ _ _ _ _ _ q545 q537 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 q517 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q549 := Oom.fuse_left _ _ _ _ _ _ q532 q300 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q550 := Oom.fuse_left _ _ _ _ _ _ q549 (Oom.L q506) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q551 := Oom.fuse_cancel _ _ _ _ _ _ q550 q537 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q553 := Oom.fuse_cancel _ _ _ _ _ _ q63 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 (Oom.L q506) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q556 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q506) (Oom.dot (Int.negSucc 0) q300 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q506))
                              have q557 := Oom.fuse_pos _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q556
                              let q559 := Oom.L (c.p ^ shield 10000)
                              let q560 := Oom.dot (Int.negSucc 0) q559 Oom.dotZ
                              have q562 := fun (q558 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q537 q560))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q559 q537 _ q560 rfl) q558)
                              have q563 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                              have q564 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                              have q565 := Oom.fuse_right _ _ _ _ _ _ q564 q207 (Int.negSucc 9999) (Int.ofNat 1) rfl
                              have q566 := Oom.fuse_left _ _ _ _ _ _ q565 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                              have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q559 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q571 := fun (q569 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q569)
                              have q572 := Oom.fuse_right _ _ _ _ _ _ q57 q207 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q573 := Oom.fuse_left _ _ _ _ _ _ q572 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q576 := Oom.fuse_cancel _ _ _ _ _ _ q63 q207 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q579 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                              have q580 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q207 Oom.dotZ)) :) q579
                              have q581 := Oom.fuse_pos _ _ _ _ _ _ q578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q580
                              have q582 := Oom.fuse_neg _ _ _ _ _ _ q575 rfl rfl rfl false false q581
                              have q583 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q571 q582)
                              have q584 := Oom.fuse_cancel _ _ _ _ _ _ q576 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q586 := Oom.fuse_pos _ _ _ _ _ _ q585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q583
                              have q587 := Oom.fuse_neg _ _ _ _ _ _ q568 rfl rfl rfl false false q586
                              have q588 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q559 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q563 q587
                              have q589 := Oom.fuse_cancel _ _ _ _ _ _ q532 q559 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q590 := Oom.fuse_both _ _ _ _ _ _ q589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q591 := Oom.fuse_pos _ _ _ _ _ _ q590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q588)
                              have q592 := Oom.fuse_left _ _ _ _ _ _ q543 q559 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 q537 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q595 := Oom.fuse_neg _ _ _ _ _ _ q594 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q591
                              have q596 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q562 q595)
                              have q597 := Oom.fuse_pos _ _ _ _ _ _ q552 rfl rfl rfl true _ q557 q596
                              have q598 := Oom.fuse_neg _ _ _ _ _ _ q548 rfl rfl rfl false false q597
                              have q599 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                              have q600 := Oom.fuse_right _ _ _ _ _ _ q599 q207 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                              have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q242 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q603 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                              have q604 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q605 := Oom.fuse_right _ _ _ _ _ _ q603 q151 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q604
                              have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q207 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q608 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                              have q609 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q610 := Oom.fuse_right _ _ _ _ _ _ q608 q69 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q609
                              have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q151 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q613 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                              have q614 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q615 := Oom.fuse_right _ _ _ _ _ _ q613 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q614
                              have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q69 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                (Int.ofNat 0))
                              have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q618 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q56 q67)
                              have q619 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q20 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q621 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q622 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q621
                              have q623 := Oom.fuse_pos _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q624 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q116 q149)
                              have q625 := Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl false _ q623 q624
                              have q626 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q173 q205)
                              have q627 := Oom.fuse_pos _ _ _ _ _ _ q612 rfl rfl rfl false _ q625 q626
                              have q628 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q230 q240)
                              have q629 := Oom.fuse_pos _ _ _ _ _ _ q607 rfl rfl rfl false _ q627 q628
                              have q630 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q266 q298)
                              have q631 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl false _ q629 q630
                              have q632 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q323 q333)
                              have q633 := Oom.fuse_right _ _ _ _ _ _ q63 q242 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                              have q634 := Oom.fuse_cancel _ _ _ _ _ _ q633 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q636 := Oom.fuse_pos _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q631 q632
                              have q637 := Oom.fuse_right _ _ _ _ _ _ q63 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q638 := Oom.fuse_cancel _ _ _ _ _ _ q637 (Oom.L q506) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q640 := Oom.fuse_pos _ _ _ _ _ _ q639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q636 q556
                              let q641 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q517 (Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.negSucc 9999) q207 Oom.dotZ)))
                              have q642 := Oom.FM.Forward.constImp (Oom.Miss false q641) _ q640
                              have q643 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                              have q644 := Oom.fuse_right _ _ _ _ _ _ q643 q151 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                              have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q207 (Int.negSucc 9999) (Int.ofNat 1) rfl
                              have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q647 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                              have q648 := Oom.fuse_right _ _ _ _ _ _ q647 q69 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                              have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q151 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q651 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                              have q652 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q653 := Oom.fuse_right _ _ _ _ _ _ q651 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q652
                              have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q69 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q656 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q20 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q658 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q659 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q658
                              have q660 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q661 := Oom.fuse_pos _ _ _ _ _ _ q655 rfl rfl rfl false _ q660 q624
                              have q662 := Oom.fuse_pos _ _ _ _ _ _ q650 rfl rfl rfl false _ q661 q626
                              have q663 := Oom.fuse_pos _ _ _ _ _ _ q646 rfl rfl rfl false _ q662 q628
                              have q664 := Oom.fuse_right _ _ _ _ _ _ q63 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q537 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q667 := Oom.fuse_pos _ _ _ _ _ _ q666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q663 q596
                              have q668 := Oom.FM.Forward.constImp (Oom.Miss false q641) _ q667
                              have q669 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q542 q598 q642 q668)
                              have q670 := Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl true _ Oom.miss_zero q669
                              have q671 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                              have q672 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                              have q673 := Oom.fuse_right _ _ _ _ _ _ q672 q151 (Int.ofNat 4) (Int.negSucc 0) rfl
                              have q674 := Oom.fuse_left _ _ _ _ _ _ q673 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                              have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q677 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                              have q678 := Oom.fuse_right _ _ _ _ _ _ q57 q151 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q679 := Oom.fuse_left _ _ _ _ _ _ q678 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q682 := Oom.fuse_cancel _ _ _ _ _ _ q63 q151 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q683 := Oom.fuse_cancel _ _ _ _ _ _ q682 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q685 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                              have q686 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q151 Oom.dotZ)) :) q685
                              have q687 := Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q686
                              have q688 := Oom.fuse_neg _ _ _ _ _ _ q681 rfl rfl rfl false false q687
                              have q689 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q677 q688
                              have q690 := Oom.fuse_cancel _ _ _ _ _ _ q682 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q691 := Oom.fuse_both _ _ _ _ _ _ q690 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q692 := Oom.fuse_pos _ _ _ _ _ _ q691 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q689)
                              have q693 := Oom.fuse_neg _ _ _ _ _ _ q676 rfl rfl rfl false false q692
                              have q694 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                              have q695 := Oom.fuse_right _ _ _ _ _ _ q694 q69 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                              have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 q151 (Int.negSucc 3) (Int.ofNat 1) rfl
                              have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q698 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 1)
                              have q699 := Oom.fuse_right _ _ _ _ _ _ q698 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                              have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q69 (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q702 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q20 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q704 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q705 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q704
                              have q706 := Oom.fuse_pos _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q707 := Oom.fuse_pos _ _ _ _ _ _ q701 rfl rfl rfl true _ q706 q624
                              have q708 := Oom.fuse_pos _ _ _ _ _ _ q697 rfl rfl rfl true _ q707 q626
                              have q709 := Oom.fuse_cancel _ _ _ _ _ _ q463 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q711 := Oom.fuse_neg _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q708
                              have q712 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q516 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q520) _ q671 q693 q711
                              have q713 := Oom.fuse_pos _ _ _ _ _ _ q531 rfl rfl rfl true _ q670 (Oom.FM.Forward.toHolds _ _ q712)
                              have q714 := Oom.fuse_neg _ _ _ _ _ _ q526 rfl rfl rfl false false q713
                              have q715 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                              have q716 := Oom.fuse_right _ _ _ _ _ _ q672 q151 (Int.negSucc 3) (Int.ofNat 1) rfl
                              have q717 := Oom.fuse_left _ _ _ _ _ _ q716 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                              have q718 := Oom.fuse_cancel _ _ _ _ _ _ q717 q516 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q722 := fun (q720 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q720)
                              have q723 := Oom.fuse_right _ _ _ _ _ _ q57 q151 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q724 := Oom.fuse_left _ _ _ _ _ _ q723 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q727 := Oom.fuse_cancel _ _ _ _ _ _ q63 q151 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q730 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                              have q731 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q151 Oom.dotZ)) :) q730
                              have q732 := Oom.fuse_pos _ _ _ _ _ _ q729 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q731
                              have q733 := Oom.fuse_neg _ _ _ _ _ _ q726 rfl rfl rfl false false q732
                              have q734 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q722 q733)
                              have q735 := Oom.fuse_cancel _ _ _ _ _ _ q727 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q737 := Oom.fuse_pos _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q734
                              have q738 := Oom.fuse_neg _ _ _ _ _ _ q719 rfl rfl rfl false false q737
                              have q739 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q516 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q715 q738
                              have q740 := Oom.fuse_right _ _ _ _ _ _ q63 q151 (Int.negSucc 3) (Int.negSucc 3) rfl
                              have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 q516 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q743 := Oom.fuse_pos _ _ _ _ _ _ q705 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q744 := Oom.fuse_pos _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q743 q624
                              have q745 := Oom.fuse_pos _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q744 q626
                              have q746 := Oom.fuse_pos _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q745 (Oom.FM.Forward.toHolds _ _ q739)
                              let q747 := Oom.dot (Int.negSucc 9999) q207 (Oom.dot (Int.ofNat 4) q151 Oom.dotZ)
                              have q748 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q507 (Oom.dot (Int.negSucc 0) q300 q747)))) _ q746
                              have q749 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q522 q714 q748)
                              have q750 := Oom.fuse_cancel _ _ _ _ _ _ q453 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q507 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q753 := Oom.fuse_pos _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q749
                              have q754 := Oom.fuse_neg _ _ _ _ _ _ q514 rfl rfl rfl false false q753
                              have q755 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q510 q754)
                              have q756 := Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q504 q755
                              have q757 := Oom.fuse_neg _ _ _ _ _ _ q481 rfl rfl rfl false false q756
                              have q758 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                              have q759 := Oom.fuse_right _ _ _ _ _ _ q758 q151 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                              have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 q207 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q762 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                              have q763 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q764 := Oom.fuse_right _ _ _ _ _ _ q762 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q763
                              have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q69 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q767 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 q20 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                (@Eq.refl ℤ (Int.ofNat 0))
                              have q769 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q770 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q769
                              have q771 := Oom.fuse_pos _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q772 := Oom.fuse_pos _ _ _ _ _ _ q766 rfl rfl rfl false _ q771 q624
                              have q773 := Oom.fuse_right _ _ _ _ _ _ q603 q69 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                              have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q151 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q776 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q772 q626
                              have q777 := Oom.fuse_pos _ _ _ _ _ _ q761 rfl rfl rfl false _ q776 q628
                              have q778 := Oom.fuse_right _ _ _ _ _ _ q63 q207 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                              have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q781 := Oom.fuse_pos _ _ _ _ _ _ q780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q777 q630
                              have q782 := Oom.fuse_right _ _ _ _ _ _ q63 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q472 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q785 := Oom.fuse_pos _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q781 q501
                              let q786 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q459 (Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.negSucc 0) q242 q747)))
                              have q787 := Oom.FM.Forward.constImp (Oom.Miss false q786) _ q785
                              have q788 := Oom.fuse_right _ _ _ _ _ _ q63 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q789 := Oom.fuse_right _ _ _ _ _ _ q788 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q790 := Oom.fuse_right _ _ _ _ _ _ q789 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q471 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q793 := Oom.fuse_left _ _ _ _ _ _ q63 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q794 := Oom.fuse_left _ _ _ _ _ _ q793 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q795 := Oom.fuse_right _ _ _ _ _ _ q794 q242 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                              have q796 := Oom.fuse_cancel _ _ _ _ _ _ q795 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q798 := Oom.fuse_left _ _ _ _ _ _ q599 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q799 := Oom.fuse_both _ _ _ _ _ _ q798 q207 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                              have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q242 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q802 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                              have q803 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                              have q804 := Oom.fuse_both _ _ _ _ _ _ q802 q151 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q803
                              have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q207 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q807 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                              have q808 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                              have q809 := Oom.fuse_right _ _ _ _ _ _ q807 q69 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q808
                              have q810 := Oom.fuse_cancel _ _ _ _ _ _ q809 q151 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q812 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                              have q813 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q814 := Oom.fuse_right _ _ _ _ _ _ q812 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q813
                              have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q69 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                (Int.ofNat 0))
                              have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q817 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q818 := Oom.fuse_cancel _ _ _ _ _ _ q817 q20 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q819 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q820 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q819
                              have q821 := Oom.fuse_pos _ _ _ _ _ _ q820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q822 := Oom.fuse_pos _ _ _ _ _ _ q816 rfl rfl rfl false _ q821 q624
                              have q823 := Oom.fuse_pos _ _ _ _ _ _ q811 rfl rfl rfl false _ q822 q626
                              have q824 := Oom.fuse_pos _ _ _ _ _ _ q806 rfl rfl rfl false _ q823 q628
                              have q825 := Oom.fuse_pos _ _ _ _ _ _ q801 rfl rfl rfl false _ q824 q630
                              have q826 := Oom.fuse_pos _ _ _ _ _ _ q797 rfl rfl rfl false _ q825 q632
                              have q827 := Oom.fuse_pos _ _ _ _ _ _ q792 rfl rfl rfl false _ q826 q755
                              have q828 := Oom.FM.Forward.constImp (Oom.Miss false q786) _ q827
                              have q829 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q476 q757 q787 q828)
                              have q830 := Oom.fuse_cancel _ _ _ _ _ _ q455 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q832 := Oom.fuse_pos _ _ _ _ _ _ q831 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q829
                              have q833 := Oom.fuse_neg _ _ _ _ _ _ q469 rfl rfl rfl false false q832
                              have q834 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q462 q833)
                              have q835 := Oom.fuse_pos _ _ _ _ _ _ q457 rfl rfl rfl true _ Oom.miss_zero q834
                              have q836 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
                              have q837 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4000)
                              have q838 := Oom.fuse_right _ _ _ _ _ _ q837 q69 (Int.ofNat 4000) (Int.negSucc 0) rfl
                              let q839 := Oom.L c.r
                              have q840 := Oom.fuse_left _ _ _ _ _ _ q838 q839 (Int.ofNat 4000) (Int.ofNat 1) rfl
                              have q841 := Oom.fuse_cancel _ _ _ _ _ _ q840 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q843 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                              have q844 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q845 := Oom.fuse_left _ _ _ _ _ _ q844 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q846 := Oom.fuse_cancel _ _ _ _ _ _ q845 q839 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q848 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q849 := Oom.fuse_cancel _ _ _ _ _ _ q848 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q851 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                              have q852 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q69 Oom.dotZ)) :) q851
                              have q853 := Oom.fuse_pos _ _ _ _ _ _ q850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q852
                              have q854 := Oom.fuse_neg _ _ _ _ _ _ q847 rfl rfl rfl false false q853
                              have q855 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q839 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ q843 q854
                              have q856 := Oom.fuse_cancel _ _ _ _ _ _ q848 q839 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q855)
                              have q859 := Oom.fuse_neg _ _ _ _ _ _ q842 rfl rfl rfl false false q858
                              have q860 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000) (Int.ofNat 1)
                              have q861 := Oom.fuse_right _ _ _ _ _ _ q860 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999) rfl
                              have q862 := Oom.fuse_cancel _ _ _ _ _ _ q861 q69 (Int.negSucc 3999) (Int.ofNat 1) rfl
                              have q863 := Oom.fuse_both _ _ _ _ _ _ q862 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q864 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000001)
                              have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q20 (Int.negSucc 3999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q866 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000)
                              have q867 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q866
                              have q868 := Oom.fuse_pos _ _ _ _ _ _ q867 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q869 := Oom.fuse_pos _ _ _ _ _ _ q863 rfl rfl rfl true _ q868 q624
                              have q870 := Oom.fuse_cancel _ _ _ _ _ _ q407 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q872 := Oom.fuse_neg _ _ _ _ _ _ q871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q869
                              have q873 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q427 (Oom.dot (Int.ofNat 4000) q839 Oom.dotZ)))) (Oom.Miss false q430) _ q836 q859 q872
                              have q874 := Oom.fuse_pos _ _ _ _ _ _ q451 rfl rfl rfl true _ q835 (Oom.FM.Forward.toHolds _ _ q873)
                              have q875 := Oom.fuse_neg _ _ _ _ _ _ q444 rfl rfl rfl false false q874
                              have q876 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
                              have q877 := Oom.fuse_right _ _ _ _ _ _ q837 q69 (Int.negSucc 3999) (Int.ofNat 1) rfl
                              have q878 := Oom.fuse_left _ _ _ _ _ _ q877 q839 (Int.negSucc 3999) (Int.negSucc 0) rfl
                              have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q427 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q883 := fun (q881 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q839 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q839 _ _ rfl) q881)
                              have q884 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q885 := Oom.fuse_left _ _ _ _ _ _ q884 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q839 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q888 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q889 := Oom.fuse_cancel _ _ _ _ _ _ q888 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q891 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                              have q892 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) q69 Oom.dotZ)) :) q891
                              have q893 := Oom.fuse_pos _ _ _ _ _ _ q890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q892
                              have q894 := Oom.fuse_neg _ _ _ _ _ _ q887 rfl rfl rfl false false q893
                              have q895 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q883 q894)
                              have q896 := Oom.fuse_cancel _ _ _ _ _ _ q888 q839 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q898 := Oom.fuse_pos _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q895
                              have q899 := Oom.fuse_neg _ _ _ _ _ _ q880 rfl rfl rfl false false q898
                              have q900 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q427 (Oom.dot (Int.negSucc 3999) q839 Oom.dotZ)))) _ q876 q899
                              have q901 := Oom.fuse_right _ _ _ _ _ _ q63 q69 (Int.negSucc 3999) (Int.negSucc 3999) rfl
                              have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q427 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q904 := Oom.fuse_pos _ _ _ _ _ _ q867 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q905 := Oom.fuse_pos _ _ _ _ _ _ q863 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q904 q624
                              have q906 := Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q905 (Oom.FM.Forward.toHolds _ _ q900)
                              have q907 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q423 q372))) _ q906
                              have q908 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q440 q875 q907)
                              have q909 := Oom.fuse_cancel _ _ _ _ _ _ q419 q423 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q911 := Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q908
                              have q912 := Oom.fuse_left _ _ _ _ _ _ q411 q423 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 (Oom.L (target c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q914 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q915 := Oom.fuse_neg _ _ _ _ _ _ q914 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q911
                              have q916 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q425 q915)
                              have q917 := Oom.fuse_pos _ _ _ _ _ _ q421 rfl rfl rfl true _ Oom.miss_zero q916
                              have q918 := Oom.fuse_neg _ _ _ _ _ _ q414 rfl rfl rfl false false q917
                              let q920 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (aim c)) (Oom.dot (Int.ofNat 1) q300 (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.ofNat 10000) q207 (Oom.dot (Int.negSucc 3) q151 (Oom.dot
                                (Int.ofNat 1) q69 Oom.dotZ))))))
                              let q922 := Oom.dot (Int.ofNat 1) (Oom.L (aim c)) q375
                              have q930 := Oom.fuse_both _ _ _ _ _ _ q63 q69 (Int.negSucc 9990) (Int.ofNat 1) (Int.negSucc 9989) rfl
                              have q931 := Oom.fuse_right _ _ _ _ _ _ q930 q151 (Int.negSucc 3) (Int.negSucc 3) rfl
                              have q932 := Oom.fuse_right _ _ _ _ _ _ q931 q207 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                              have q933 := Oom.fuse_right _ _ _ _ _ _ q932 q242 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q934 := Oom.fuse_right _ _ _ _ _ _ q933 q300 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q935 := Oom.fuse_left _ _ _ _ _ _ q934 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 (Oom.L (aim c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.ofNat 4) (Int.ofNat 6) (Int.ofNat 10) rfl
                              have q941 := fun (q919 : Oom.Miss false q920 → False) (q921 : Oom.Miss true q73 → Oom.Miss true q376 → Oom.Miss true q354 → Oom.Miss true q74 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q922) → False)
                                (q923 : Oom.Miss true q73) (q924 : Oom.Miss true q376) (q925 : Oom.Miss true q354) (q926 : Oom.Miss true q74) (q927 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot
                                (Int.ofNat 1) q300 (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.ofNat 10000) q207 (Oom.dot (Int.negSucc 3) q151 (Oom.dot (Int.negSucc 9989) q69 Oom.dotZ)))))))) => have q939 := (fun
                                (q929 : Oom.Holds false q920) => have q938 := (Oom.fuse_pos _ _ _ _ _ _ q937 rfl rfl rfl true _ q927 q929 :); (q921 q923 q924 q925 q926 q938 :) :);
                                (Oom.pivot _ _ (fun (q928 : Oom.Miss false q920) => q919 q928) q939 :)
                              have q942 := Oom.eq_le (aim c) _ (@Eq.refl ℕ (64 * c.r * c.E))
                              have q943 := Oom.fuse_right _ _ _ _ _ _ q844 q151 (Int.negSucc 3) (Int.ofNat 4) rfl
                              have q944 := Oom.fuse_right _ _ _ _ _ _ q943 q207 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q945 := Oom.fuse_right _ _ _ _ _ _ q944 q242 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q946 := Oom.fuse_right _ _ _ _ _ _ q945 q300 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              let q947 := Oom.L (64 * c.r * c.E)
                              have q948 := Oom.fuse_left _ _ _ _ _ _ q946 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q949 := Oom.fuse_cancel _ _ _ _ _ _ q948 (Oom.L (aim c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) rfl
                              have q951 := Oom.fuse_cancel _ _ _ _ _ _ q848 q151 (Int.ofNat 4) (Int.negSucc 3) rfl
                              have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q207 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                              have q953 := Oom.fuse_cancel _ _ _ _ _ _ q952 q242 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q300 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 q947 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                              have q957 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (64 * c.r * c.E))
                              let q958 := Oom.L (64 * c.r)
                              have q959 := Oom.fuse_left _ _ _ _ _ _ q946 q428 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q960 := Oom.fuse_left _ _ _ _ _ _ q959 q958 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q961 := Oom.fuse_cancel _ _ _ _ _ _ q960 q947 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q962 := Oom.fuse_both _ _ _ _ _ _ q961 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                              have q963 := Oom.fuse_left _ _ _ _ _ _ q848 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q964 := Oom.fuse_left _ _ _ _ _ _ q963 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q965 := Oom.fuse_left _ _ _ _ _ _ q964 q242 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q966 := Oom.fuse_left _ _ _ _ _ _ q965 q300 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q967 := Oom.fuse_left _ _ _ _ _ _ q966 q428 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 q958 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                              have q970 := Oom.fuse_cancel _ _ _ _ _ _ q63 q151 (Int.ofNat 4) (Int.negSucc 3) rfl
                              have q971 := Oom.fuse_cancel _ _ _ _ _ _ q970 q207 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                              have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q300 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q974 := Oom.fuse_cancel _ _ _ _ _ _ q973 q428 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q976 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                              have q977 := Oom.fuse_right _ _ _ _ _ _ q57 q151 (Int.negSucc 3) (Int.ofNat 4) rfl
                              have q978 := Oom.fuse_right _ _ _ _ _ _ q977 q207 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q979 := Oom.fuse_right _ _ _ _ _ _ q978 q242 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q980 := Oom.fuse_right _ _ _ _ _ _ q979 q300 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q981 := Oom.fuse_left _ _ _ _ _ _ q980 q459 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q428 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q986 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                              have q988 := fun (q984 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q459 (Oom.dot (Int.ofNat 1) q471 (Oom.dot (Int.ofNat 1) q472 Oom.dotZ))))) (q985 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU q460)) => And.left q986 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q459 _ _ _ (@Oom.Order.step _ _ q472 q471 _ _ rfl) rfl) q984) q985
                              have q989 := Oom.fuse_left _ _ _ _ _ _ q979 q472 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q990 := Oom.fuse_right _ _ _ _ _ _ q989 q300 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q991 := Oom.fuse_left _ _ _ _ _ _ q990 q471 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 q459 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q994 := Oom.fuse_left _ _ _ _ _ _ q971 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q995 := Oom.fuse_left _ _ _ _ _ _ q994 q472 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q996 := Oom.fuse_cancel _ _ _ _ _ _ q995 q300 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 q471 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q999 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                              have q1000 := Oom.fuse_right _ _ _ _ _ _ q57 q242 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1001 := Oom.fuse_left _ _ _ _ _ _ q1000 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q472 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q63 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1007 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                              have q1008 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q242 Oom.dotZ)) :) q1007
                              have q1009 := Oom.fuse_pos _ _ _ _ _ _ q1006 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1008
                              have q1010 := Oom.fuse_neg _ _ _ _ _ _ q1003 rfl rfl rfl false false q1009
                              have q1011 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q472 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q999 q1010
                              have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q472 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1014 := Oom.fuse_pos _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1011)
                              have q1015 := Oom.fuse_right _ _ _ _ _ _ q978 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1016 := Oom.fuse_left _ _ _ _ _ _ q1015 q507 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q1016 q471 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1022 := fun (q1019 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q507 (Oom.dot (Int.negSucc 0) q516 (Oom.dot (Int.ofNat 1) q517 Oom.dotZ))))) (q1020 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU q508)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q507 _ _ _ (@Oom.Order.step _ _ q517 q516 _ _ rfl) rfl) q1019) q1020
                              have q1023 := Oom.fuse_left _ _ _ _ _ _ q1015 q517 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1024 := Oom.fuse_left _ _ _ _ _ _ q1023 q516 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q507 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1027 := Oom.fuse_left _ _ _ _ _ _ q970 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1028 := Oom.fuse_left _ _ _ _ _ _ q1027 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1029 := Oom.fuse_left _ _ _ _ _ _ q1028 q517 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q516 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q63 q207 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                              have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q1032 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q1033 q517 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1038 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q506 * c.h))
                              have q1040 := fun (q1036 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q517 (Oom.dot (Int.ofNat 1) q537 (Oom.dot (Int.ofNat 1) (Oom.L q506) Oom.dotZ))))) (q1037 : Oom.Miss false
                                (Oom.dot (Int.negSucc 0) Oom.dotU q518)) => And.left q1038 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q517 _ _ _ (@Oom.Order.step _ _ _ q537 _ _ rfl) rfl) q1036) q1037
                              have q1041 := Oom.fuse_right _ _ _ _ _ _ q57 q207 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q1042 := Oom.fuse_right _ _ _ _ _ _ q1041 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1043 := Oom.fuse_left _ _ _ _ _ _ q1042 (Oom.L q506) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1044 := Oom.fuse_left _ _ _ _ _ _ q1043 q537 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 q517 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1047 := Oom.fuse_left _ _ _ _ _ _ q1032 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1048 := Oom.fuse_left _ _ _ _ _ _ q1047 (Oom.L q506) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q1048 q537 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1050 := Oom.fuse_both _ _ _ _ _ _ q1049 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1051 := Oom.fuse_cancel _ _ _ _ _ _ q63 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 (Oom.L q506) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1054 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q506) (Oom.dot (Int.ofNat 1) q300 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q506))
                              have q1055 := Oom.fuse_pos _ _ _ _ _ _ q1053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1054
                              have q1056 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                              have q1057 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                              have q1058 := Oom.fuse_right _ _ _ _ _ _ q564 q207 (Int.ofNat 10000) (Int.negSucc 0) rfl
                              have q1059 := Oom.fuse_left _ _ _ _ _ _ q1058 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                              have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q1059 q559 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1062 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                              have q1063 := Oom.fuse_right _ _ _ _ _ _ q57 q207 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1064 := Oom.fuse_left _ _ _ _ _ _ q1063 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q63 q207 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1070 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                              have q1071 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q207 Oom.dotZ)) :) q1070
                              have q1072 := Oom.fuse_pos _ _ _ _ _ _ q1069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1071
                              have q1073 := Oom.fuse_neg _ _ _ _ _ _ q1066 rfl rfl rfl false false q1072
                              have q1074 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q1062 q1073
                              have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1067 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1077 := Oom.fuse_pos _ _ _ _ _ _ q1076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1074)
                              have q1078 := Oom.fuse_neg _ _ _ _ _ _ q1061 rfl rfl rfl false false q1077
                              have q1079 := Oom.fuse_pos _ _ _ _ _ _ q646 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q152 _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q70 _ q655
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q21 _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                (Int.negSucc 0) rfl) q618) q624) q626) q628
                              have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q1041 q559 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q1082 := Oom.fuse_neg _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1079
                              have q1083 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q559 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU q560)) _ q1057 q1078 q1082
                              have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1032 q559 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1083)
                              have q1087 := Oom.fuse_left _ _ _ _ _ _ q1041 q559 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q537 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1090 := Oom.fuse_neg _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1086
                              have q1091 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q537 (Oom.dot (Int.ofNat 1) q559 Oom.dotZ)))) _ q1056 q1090
                              have q1092 := Oom.fuse_pos _ _ _ _ _ _ q1050 rfl rfl rfl true _ q1055 (Oom.FM.Forward.toHolds _ _ q1091)
                              have q1093 := Oom.fuse_neg _ _ _ _ _ _ q1046 rfl rfl rfl false false q1092
                              have q1094 := Oom.fuse_left _ _ _ _ _ _ q63 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1095 := Oom.fuse_right _ _ _ _ _ _ q1094 q242 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                              have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1095 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1098 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                              have q1099 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                              have q1100 := Oom.fuse_right _ _ _ _ _ _ q1098 q69 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) q1099
                              have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1100 q151 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1103 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                              have q1104 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q1105 := Oom.fuse_right _ _ _ _ _ _ q1103 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1104
                              have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1105 q69 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                (Int.ofNat 0))
                              have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q20
                                (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1110 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q1111 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1110
                              have q1112 := Oom.fuse_pos _ _ _ _ _ _ q1111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q1113 := Oom.fuse_pos _ _ _ _ _ _ q1107 rfl rfl rfl true _ q1112 q624
                              have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1102 rfl rfl rfl true _ q1113 q626
                              have q1115 := Oom.fuse_right _ _ _ _ _ _ q802 q151 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) rfl
                              have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q207 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1118 := Oom.fuse_pos _ _ _ _ _ _ q1117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1114 q628
                              have q1119 := Oom.fuse_both _ _ _ _ _ _ q599 q207 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                              have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q242 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1118 q630
                              have q1123 := Oom.fuse_pos _ _ _ _ _ _ q1097 rfl rfl rfl true _ q1122 q632
                              have q1124 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q517 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1125 := Oom.fuse_both _ _ _ _ _ _ q1124 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1126 := Oom.fuse_neg _ _ _ _ _ _ q1125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1123
                              have q1127 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1040 q1093 q1126)
                              have q1128 := Oom.fuse_pos _ _ _ _ _ _ q1035 rfl rfl rfl true _ Oom.miss_zero q1127
                              have q1129 := Oom.fuse_pos _ _ _ _ _ _ q1031 rfl rfl rfl true _ q1128 (Oom.FM.Forward.toHolds _ _ q739)
                              have q1130 := Oom.fuse_neg _ _ _ _ _ _ q1026 rfl rfl rfl false false q1129
                              have q1131 := Oom.fuse_pos _ _ _ _ _ _ q806 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q152 _ q811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q70 _ q816
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q21 _ q820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                (Int.negSucc 0) rfl) q618) q624) q626) q628
                              have q1132 := Oom.fuse_pos _ _ _ _ _ _ q801 rfl rfl rfl true _ q1131 q630
                              have q1133 := Oom.fuse_pos _ _ _ _ _ _ q797 rfl rfl rfl true _ q1132 q632
                              have q1134 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q507 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1135 := Oom.fuse_both _ _ _ _ _ _ q1134 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1136 := Oom.fuse_neg _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1133
                              have q1137 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1022 q1130 q1136)
                              have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q971 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1139 := Oom.fuse_cancel _ _ _ _ _ _ q1138 q507 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1140 := Oom.fuse_both _ _ _ _ _ _ q1139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1141 := Oom.fuse_pos _ _ _ _ _ _ q1140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1137
                              have q1142 := Oom.fuse_neg _ _ _ _ _ _ q1018 rfl rfl rfl false false q1141
                              have q1143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q471 (Oom.dot (Int.ofNat 1) q507 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                (Scale.P_eq c))) q1142
                              have q1144 := Oom.fuse_pos _ _ _ _ _ _ q998 rfl rfl rfl true _ q1014 (Oom.FM.Forward.toHolds _ _ q1143)
                              have q1145 := Oom.fuse_neg _ _ _ _ _ _ q993 rfl rfl rfl false false q1144
                              have q1146 := Oom.fuse_left _ _ _ _ _ _ q253 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 q207 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                              have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q1147 q242 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1149 := Oom.fuse_both _ _ _ _ _ _ q1148 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1150 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                              have q1151 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q1152 := Oom.fuse_right _ _ _ _ _ _ q1150 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1151
                              have q1153 := Oom.fuse_cancel _ _ _ _ _ _ q1152 q69 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                (Int.ofNat 0))
                              have q1154 := Oom.fuse_both _ _ _ _ _ _ q1153 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1155 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q1155 q20
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1157 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q1158 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1157
                              have q1159 := Oom.fuse_pos _ _ _ _ _ _ q1158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1154 rfl rfl rfl true _ q1159 q624
                              have q1161 := Oom.fuse_right _ _ _ _ _ _ q161 q69 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) rfl
                              have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q151 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1164 := Oom.fuse_pos _ _ _ _ _ _ q1163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1160 q626
                              have q1165 := Oom.fuse_both _ _ _ _ _ _ q218 q151 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) rfl
                              have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q207 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1168 := Oom.fuse_pos _ _ _ _ _ _ q1167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1164 q628
                              have q1169 := Oom.fuse_pos _ _ _ _ _ _ q1149 rfl rfl rfl true _ q1168 q630
                              have q1170 := Oom.fuse_both _ _ _ _ _ _ q794 q242 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                              have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1172 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1173 := Oom.fuse_pos _ _ _ _ _ _ q1172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1169 q632
                              have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q980 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1176 := Oom.fuse_neg _ _ _ _ _ _ q1175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1173
                              have q1177 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q988 q1145 q1176)
                              have q1178 := Oom.fuse_cancel _ _ _ _ _ _ q973 q459 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1179 := Oom.fuse_both _ _ _ _ _ _ q1178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1177
                              have q1181 := Oom.fuse_neg _ _ _ _ _ _ q983 rfl rfl rfl false false q1180
                              have q1182 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q428 (Oom.dot (Int.ofNat 1) q459 Oom.dotZ)))) _ q976 q1181
                              have q1183 := Oom.fuse_pos _ _ _ _ _ _ q975 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1182)
                              have q1184 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (64 * c.r))
                              have q1185 := Oom.fuse_left _ _ _ _ _ _ q844 q839 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1186 := Oom.fuse_left _ _ _ _ _ _ q1185 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q958 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                              have q1189 := Oom.fuse_left _ _ _ _ _ _ q63 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1190 := Oom.fuse_left _ _ _ _ _ _ q1189 q839 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q1190 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1192 := Oom.fuse_both _ _ _ _ _ _ q1191 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1193 := Oom.fuse_pos _ _ _ _ _ _ q1192 rfl rfl rfl true _ q858 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 64 rfl 6 (@Eq.refl Bool true)))
                              have q1194 := Oom.fuse_neg _ _ _ _ _ _ q1188 rfl rfl rfl false false q1193
                              have q1195 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000007)
                              have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q1195 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1197 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000006)
                              have q1198 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.negSucc 6) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1197
                              have q1199 := Oom.fuse_pos _ _ _ _ _ _ q1198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q1200 := Oom.fuse_right _ _ _ _ _ _ q63 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                              have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q1200 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                              have q1203 := Oom.fuse_pos _ _ _ _ _ _ q1202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1199 q624
                              have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q844 q958 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1205 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
                              have q1206 := Oom.fuse_neg _ _ _ _ _ _ q1205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
                              have q1207 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q958 (Oom.dot (Int.ofNat 1) (Oom.L 64) (Oom.dot (Int.ofNat 1) q839 Oom.dotZ))))) (Oom.Miss false
                                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q958 Oom.dotZ))) _ (And.left q1184) q1194 q1206
                              have q1208 := Oom.fuse_pos _ _ _ _ _ _ q969 rfl rfl rfl true _ q1183 (Oom.FM.Forward.toHolds _ _ q1207)
                              have q1209 := Oom.fuse_neg _ _ _ _ _ _ q962 rfl rfl rfl false false q1208
                              have q1210 := Oom.fuse_left _ _ _ _ _ _ q1189 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1211 := Oom.fuse_left _ _ _ _ _ _ q1210 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1212 := Oom.fuse_both _ _ _ _ _ _ q1211 q242 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                              have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q1212 q300 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1214 := Oom.fuse_both _ _ _ _ _ _ q1213 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                              have q1215 := Oom.fuse_left _ _ _ _ _ _ q253 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1216 := Oom.fuse_left _ _ _ _ _ _ q1215 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1217 := Oom.fuse_both _ _ _ _ _ _ q1216 q207 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                              have q1218 := Oom.fuse_cancel _ _ _ _ _ _ q1217 q242 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1219 := Oom.fuse_both _ _ _ _ _ _ q1218 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                              have q1220 := Oom.fuse_left _ _ _ _ _ _ q218 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 q151 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q220
                              have q1222 := Oom.fuse_cancel _ _ _ _ _ _ q1221 q207 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1223 := Oom.fuse_both _ _ _ _ _ _ q1222 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                              have q1224 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001) (Int.ofNat 1)
                              have q1225 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000999999999999999999999999999999999999)
                              have q1226 := Oom.fuse_right _ _ _ _ _ _ q1224 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000999999999999999999999999999999999999) q1225
                              have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1226 q69 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                (Int.ofNat 0))
                              have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                              have q1229 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000)
                                (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000007)
                              have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q20
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1231 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000006)
                              have q1232 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.negSucc 6) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1231
                              have q1233 := Oom.fuse_pos _ _ _ _ _ _ q1232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q1234 := Oom.fuse_pos _ _ _ _ _ _ q1228 rfl rfl rfl true _ q1233 q624
                              have q1235 := Oom.fuse_both _ _ _ _ _ _ q161 q69 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) rfl
                              have q1236 := Oom.fuse_cancel _ _ _ _ _ _ q1235 q151 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1237 := Oom.fuse_both _ _ _ _ _ _ q1236 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                              have q1238 := Oom.fuse_pos _ _ _ _ _ _ q1237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1234 q626
                              have q1239 := Oom.fuse_pos _ _ _ _ _ _ q1223 rfl rfl rfl true _ q1238 q628
                              have q1240 := Oom.fuse_pos _ _ _ _ _ _ q1219 rfl rfl rfl true _ q1239 q630
                              have q1241 := Oom.fuse_pos _ _ _ _ _ _ q1214 rfl rfl rfl true _ q1240 q632
                              have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q946 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                              have q1244 := Oom.fuse_neg _ _ _ _ _ _ q1243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1241
                              have q1245 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q947 (Oom.dot (Int.ofNat 1) q958 (Oom.dot (Int.ofNat 1) q428 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q947 Oom.dotZ))) _ (And.left q957) q1209 q1244
                              have q1246 := Oom.fuse_pos _ _ _ _ _ _ q956 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1245)
                              have q1247 := Oom.fuse_neg _ _ _ _ _ _ q950 rfl rfl rfl false false q1246
                              have q1248 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (aim c)) (Oom.dot (Int.ofNat 1) q947 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q942) q1247
                              let q1250 := Oom.dot (Int.ofNat 3) Oom.dotU q72
                              let q1251 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (aim c + x)) q375)
                              have q1263 := Oom.fuse_right _ _ _ _ _ _ q364 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1264 := Oom.fuse_left _ _ _ _ _ _ q1263 (Oom.L (aim c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1264 (Oom.L (aim c + x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
                              have q1268 := Oom.fuse_cancel _ _ _ _ _ _ q364 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 (Oom.L (aim c + x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
                              have q1273 := fun (q1249 : Oom.Miss true q1250 → Oom.Miss true q376 → Oom.Miss true q354 → Oom.Miss true q74 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q922) → Oom.Miss true q1251 → False)
                                (q1252 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (aim c + x)) (Oom.dot (Int.ofNat 1) (Oom.L (aim c)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                (Oom.dot (Int.negSucc 0) (Oom.L (aim c + x)) (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))) → False) (q1253 : Oom.Miss true q73) (q1254 : Oom.Miss true q376) (q1255 : Oom.Miss true q354)
                                (q1256 : Oom.Miss true q74) (q1257 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q922)) => have q1259 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q72 rfl q1253 :);
                                have q1260 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q922 rfl q1257 :); have q1261 := (fun (q1258 : Oom.Miss true q1251) => q1249 q1259 q1254 q1255 q1256 q1260 q1258 :); have q1272 := (fun
                                (q1262 : Oom.Holds true q1251) => have q1267 := (Oom.fuse_pos _ _ _ _ _ _ q1266 rfl rfl rfl false _ q1257 q1262 :); have q1271 := (Oom.fuse_pos _ _ _ _ _ _ q1270 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) false _ q1253 q1262 :); (q1252 q1267 q1271 :) :); (Oom.pivot _ _ q1261 q1272 :)
                              let q1275 := Oom.L (aim c + (aim c + x))
                              let q1276 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1275 q375)
                              have q1287 := Oom.fuse_left _ _ _ _ _ _ q1263 (Oom.L (aim c + x)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q1275 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                              have q1293 := fun (q1274 : Oom.Miss true q1276 → Oom.Miss true q1250 → Oom.Miss true q376 → Oom.Miss true q354 → Oom.Miss true q74 → False) (q1277 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                (Int.negSucc 0) q1275 (Oom.dot (Int.ofNat 1) (Oom.L (aim c)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1275 (Oom.dot (Int.ofNat 1) (Oom.L
                                (aim c + x)) Oom.dotZ))) → False) (q1278 : Oom.Miss true q1250) (q1279 : Oom.Miss true q376) (q1280 : Oom.Miss true q354) (q1281 : Oom.Miss true q74) (q1282 : Oom.Miss true (Oom.dot
                                (Int.ofNat 3) Oom.dotU q922)) (q1283 : Oom.Miss true q1251) => have q1285 := (fun (q1284 : Oom.Miss true q1276) => q1274 q1284 q1278 q1279 q1280 q1281 :); have q1292 := (fun (q1286 : Oom.Holds true q1276) =>
                                have q1290 := (Oom.fuse_pos _ _ _ _ _ _ q1289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1283 q1286 :); (q1277 (@Oom.fuse_pos _ _ _ _ q1276 _ (@Oom.fuse_both _ _ _ _ _ q922
                                (@Oom.fuse_cancel _ _ _ _ q375 q922 q1264 q1275 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1282 q1286) q1290 :) :);
                                (Oom.pivot _ _ q1285 q1292 :)
                              let q1295 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Turn.goal c x)) (Oom.dot (Int.ofNat 1) q1275 Oom.dotZ))
                              let q1297 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Turn.goal c x)) q375)
                              have q1306 := Oom.fuse_left _ _ _ _ _ _ q63 q69 (Int.negSucc 9990) (Int.negSucc 9990) rfl
                              have q1307 := Oom.fuse_left _ _ _ _ _ _ q1306 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1308 := Oom.fuse_right _ _ _ _ _ _ q1307 q1275 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1309 := Oom.fuse_cancel _ _ _ _ _ _ q1308 (Oom.L (Turn.goal c x)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1310 := Oom.fuse_both _ _ _ _ _ _ q1309 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                              have q1313 := fun (q1294 : Oom.Miss false q1295 → False) (q1296 : Oom.Miss true q1297 → Oom.Miss true q1250 → Oom.Miss true q376 → Oom.Miss true q354 → Oom.Miss true q74 → False) (q1298 : Oom.Miss true q1276)
                                (q1299 : Oom.Miss true q1250) (q1300 : Oom.Miss true q376) (q1301 : Oom.Miss true q354) (q1302 : Oom.Miss true q74) => have q1304 := (fun (q1303 : Oom.Miss false q1295) => q1294 q1303 :); have q1312 := (fun
                                (q1305 : Oom.Holds false q1295) => have q1311 := (Oom.fuse_pos _ _ _ _ _ _ q1310 rfl rfl rfl true _ q1298 q1305 :); (q1296 q1311 q1299 q1300 q1301 q1302 :) :); (Oom.pivot _ _ q1304 q1312 :)
                              have q1314 := Oom.eq_le (Turn.goal c x) _ (@Eq.refl ℕ (aim c + (aim c + x)))
                              let q1316 := Oom.L (rates m.shape.market + 1)
                              let q1317 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1316 q72)
                              have q1327 := Oom.fuse_left _ _ _ _ _ _ q364 q353 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q1316 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                              have q1331 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1332 := Oom.fuse_right _ _ _ _ _ _ q1331 q69 (Int.negSucc 9990) (Int.negSucc 9990) rfl
                              have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q1316 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                              have q1337 := fun (q1315 : Oom.Miss true q1297 → Oom.Miss true q1250 → Oom.Miss true q1317 → Oom.Miss true q376 → False) (q1318 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1316
                                (Oom.dot (Int.ofNat 1) q353 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1316 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1319 : Oom.Miss true q1297)
                                (q1320 : Oom.Miss true q1250) (q1321 : Oom.Miss true q376) (q1322 : Oom.Miss true q354) (q1323 : Oom.Miss true q74) => have q1325 := (fun (q1324 : Oom.Miss true q1317) => q1315 q1319 q1320 q1324 q1321 :);
                                have q1336 := (fun (q1326 : Oom.Holds true q1317) => have q1330 := (Oom.fuse_pos _ _ _ _ _ _ q1329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1322 q1326 :);
                                have q1335 := (Oom.fuse_pos _ _ _ _ _ _ q1334 rfl rfl rfl false _ q1323 q1326 :); (q1318 q1330 q1335 :) :); (Oom.pivot _ _ q1325 q1336 :)
                              let q1339 := Oom.L (2 * x)
                              let q1340 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))
                              have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1306 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1350 := Oom.fuse_left _ _ _ _ _ _ q1349 q1316 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q1339 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                              have q1355 := fun (q1338 : Oom.Miss false q1340 → False) (q1341 : Oom.Miss true q1297 → Oom.Miss true q1250 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1339 (Oom.dot
                                (Int.ofNat 1) q1316 q375))) → Oom.Miss true q376 → False) (q1342 : Oom.Miss true q1297) (q1343 : Oom.Miss true q1250) (q1344 : Oom.Miss true q1317) (q1345 : Oom.Miss true q376) => have q1347 := (fun
                                (q1346 : Oom.Miss false q1340) => q1338 q1346 :); have q1354 := (fun (q1348 : Oom.Holds false q1340) => have q1353 := (Oom.fuse_pos _ _ _ _ _ _ q1352 rfl rfl rfl true _ q1344 q1348 :);
                                (q1341 q1342 q1343 q1353 q1345 :) :); (Oom.pivot _ _ q1347 q1354 :)
                              have q1356 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * x)))
                              have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1358 := Oom.fuse_left _ _ _ _ _ _ q1357 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1359 := Oom.fuse_cancel _ _ _ _ _ _ q1358 q1339 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1360 := Oom.fuse_both _ _ _ _ _ _ q1359 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1361 := Oom.fuse_neg _ _ _ _ _ _ q1360 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q63 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true))))
                              have q1362 := Oom.fuse_right _ _ _ _ _ _ q63 q69 (Int.ofNat 4000) (Int.ofNat 4000) rfl
                              have q1363 := Oom.fuse_right _ _ _ _ _ _ q1362 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1364 := Oom.fuse_right _ _ _ _ _ _ q1363 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1365 := Oom.fuse_right _ _ _ _ _ _ q1364 q242 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1366 := Oom.fuse_right _ _ _ _ _ _ q1365 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1366 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1368 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                              have q1369 := Oom.fuse_left _ _ _ _ _ _ q63 q69 (Int.ofNat 4000) (Int.ofNat 4000) rfl
                              have q1370 := Oom.fuse_left _ _ _ _ _ _ q1369 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1371 := Oom.fuse_left _ _ _ _ _ _ q1370 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1372 := Oom.fuse_both _ _ _ _ _ _ q1371 q242 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                              have q1373 := Oom.fuse_cancel _ _ _ _ _ _ q1372 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1374 := Oom.fuse_both _ _ _ _ _ _ q1373 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                              have q1375 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
                              have q1376 := Oom.fuse_left _ _ _ _ _ _ q1375 q69 (Int.ofNat 4000) (Int.ofNat 2000) rfl
                              have q1377 := Oom.fuse_left _ _ _ _ _ _ q1376 q151 (Int.ofNat 4) (Int.ofNat 2) rfl
                              have q1378 := Oom.fuse_both _ _ _ _ _ _ q1377 q207 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999) rfl
                              have q1379 := Oom.fuse_cancel _ _ _ _ _ _ q1378 q242 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                              have q1380 := Oom.fuse_both _ _ _ _ _ _ q1379 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q1381 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000005000) (Int.ofNat 1)
                              have q1382 := Oom.fuse_left _ _ _ _ _ _ q1381 q69 (Int.ofNat 2000) (Int.ofNat 2000) (@Eq.refl ℤ (Int.ofNat 2000))
                              have q1383 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997)
                              have q1384 := Oom.fuse_both _ _ _ _ _ _ q1382 q151 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) q1383
                              have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q1384 q207 (Int.negSucc 500000000000000000500000000000000000000000000000004999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q1387 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998) (Int.ofNat 1)
                              have q1388 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999)
                              have q1389 := Oom.fuse_both _ _ _ _ _ _ q1387 q69 (Int.ofNat 2000) (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999) q1388
                              have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1389 q151 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1392 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000) (Int.ofNat 1)
                              have q1393 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999999999999999999999999999999999999999)
                              have q1394 := Oom.fuse_right _ _ _ _ _ _ q1392 q20 (Int.negSucc 999999999999999999999999999999999999)
                                (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999999999999999999999999999999999999999) q1393
                              have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1394 q69 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ
                                (Int.ofNat 0))
                              have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1397 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000000000000000000000000000000000000000)
                                (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000000000000000000000000000000000000000000000000000000001)
                              have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q1397 q20 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999999999999999999999999999999999999999)
                                (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1399 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000000000000000000000000000000000000000000000000000000000)
                              have q1400 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1399
                              have q1401 := Oom.fuse_pos _ _ _ _ _ _ q1400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q1402 := Oom.fuse_pos _ _ _ _ _ _ q1396 rfl rfl rfl true _ q1401 q624
                              have q1403 := Oom.fuse_pos _ _ _ _ _ _ q1391 rfl rfl rfl true _ q1402 q626
                              have q1404 := Oom.fuse_pos _ _ _ _ _ _ q1386 rfl rfl rfl true _ q1403 q628
                              have q1405 := Oom.fuse_pos _ _ _ _ _ _ q1380 rfl rfl rfl true _ q1404 q630
                              have q1406 := Oom.fuse_pos _ _ _ _ _ _ q1374 rfl rfl rfl true _ q1405 q632
                              have q1407 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q406 q918)
                              have q1408 := Oom.fuse_pos _ _ _ _ _ _ q1368 rfl rfl rfl true _ q1406 q1407
                              have q1409 := Oom.fuse_right _ _ _ _ _ _ q57 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1410 := Oom.fuse_cancel _ _ _ _ _ _ q1409 q1339 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1411 := Oom.fuse_both _ _ _ _ _ _ q1410 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                              have q1412 := Oom.fuse_neg _ _ _ _ _ _ q1411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1408
                              have q1413 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))))) (Oom.Miss false
                                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 Oom.dotZ))) _ q1356 q1361 q1412
                              let q1415 := Oom.L q4
                              let q1416 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1415 q375)
                              have q1425 := Oom.fuse_left _ _ _ _ _ _ q1263 q1316 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1426 := Oom.fuse_left _ _ _ _ _ _ q1425 q1339 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1427 := Oom.fuse_cancel _ _ _ _ _ _ q1426 q1415 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1428 := Oom.fuse_both _ _ _ _ _ _ q1427 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                              have q1432 := fun (q1414 : Oom.Miss true q1297 → Oom.Miss true q1250 → Oom.Miss true q1416 → False) (q1417 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 (Oom.dot
                                (Int.ofNat 1) q1339 (Oom.dot (Int.ofNat 1) q1316 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 Oom.dotZ)) → False) (q1418 : Oom.Miss true q1297)
                                (q1419 : Oom.Miss true q1250) (q1420 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1339 (Oom.dot (Int.ofNat 1) q1316 q375)))) (q1421 : Oom.Miss true q376) => have q1423 := (fun
                                (q1422 : Oom.Miss true q1416) => q1414 q1418 q1419 q1422 :); have q1431 := (fun (q1424 : Oom.Holds true q1416) => have q1429 := (Oom.fuse_pos _ _ _ _ _ _ q1428 rfl rfl rfl false _ q1420 q1424 :); (q1417 q1429
                                (@Oom.fuse_pos _ _ _ _ q1416 q376 (@Oom.fuse_both _ _ _ _ _ q375 (@Oom.fuse_cancel _ _ _ _ q375 q375 q1263 q1415 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1421 q1424) :) :); (Oom.pivot _ _ q1423 q1431 :)
                              let q1434 := Oom.L q5
                              let q1435 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1434 q375)
                              have q1443 := Oom.fuse_left _ _ _ _ _ _ q1263 q1415 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1444 := Oom.fuse_cancel _ _ _ _ _ _ q1443 q1434 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1445 := Oom.fuse_both _ _ _ _ _ _ q1444 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                              have q1449 := fun (q1433 : Oom.Miss true q1297 → Oom.Miss true q1435 → False) (q1436 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1434 (Oom.dot (Int.ofNat 1)
                                (Oom.L x) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1434 (Oom.dot (Int.ofNat 1) q1415 Oom.dotZ))) → False) (q1437 : Oom.Miss true q1297)
                                (q1438 : Oom.Miss true q1250) (q1439 : Oom.Miss true q1416) => have q1441 := (fun (q1440 : Oom.Miss true q1435) => q1433 q1437 q1440 :); have q1448 := (fun (q1442 : Oom.Holds true q1435) =>
                                have q1446 := (Oom.fuse_pos _ _ _ _ _ _ q1445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1439 q1442 :); (q1436 (@Oom.fuse_pos _ _ _ _ q1435 q1250 (@Oom.fuse_both _ _ _ _ _ q72
                                (@Oom.fuse_cancel _ _ _ _ q375 q72 q1268 q1434 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1438 q1442) q1446 :) :);
                                (Oom.pivot _ _ q1441 q1448 :)
                              let q1451 := Oom.L q6
                              let q1452 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1451 q375)
                              have q1458 := Oom.fuse_left _ _ _ _ _ _ q1263 (Oom.L (Turn.goal c x)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1459 := Oom.fuse_cancel _ _ _ _ _ _ q1458 q1451 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1460 := Oom.fuse_both _ _ _ _ _ _ q1459 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                              have q1462 := Oom.fuse_left _ _ _ _ _ _ q1263 q1434 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1463 := Oom.fuse_cancel _ _ _ _ _ _ q1462 q1451 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1464 := Oom.fuse_both _ _ _ _ _ _ q1463 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                              have q1468 := fun (q1450 : Oom.Miss true q1452 → False) (q1453 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1451 (Oom.dot (Int.ofNat 1) (Oom.L
                                (Turn.goal c x)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1451 (Oom.dot (Int.ofNat 1) q1434 Oom.dotZ))) → False) (q1454 : Oom.Miss true q1297)
                                (q1455 : Oom.Miss true q1435) => have q1466 := (fun (q1457 : Oom.Holds true q1452) => have q1461 := (Oom.fuse_pos _ _ _ _ _ _ q1460 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) false _ q1454 q1457 :); have q1465 := (Oom.fuse_pos _ _ _ _ _ _ q1464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1455 q1457 :); (q1453 q1461 q1465 :) :);
                                (Oom.pivot _ _ (fun (q1456 : Oom.Miss true q1452) => q1450 q1456) q1466 :)
                              let q1470 := Oom.L q3
                              have q1473 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.negSucc 9990) (Int.ofNat 9991) rfl
                              have q1474 := Oom.fuse_right _ _ _ _ _ _ q1473 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1475 := Oom.fuse_left _ _ _ _ _ _ q1474 q1470 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q1451 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.ofNat 9991) (Int.negSucc 9990) rfl
                              have q1479 := Oom.fuse_cancel _ _ _ _ _ _ q1478 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1480 := Oom.fuse_cancel _ _ _ _ _ _ q1479 q1470 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1481 := Oom.fuse_both _ _ _ _ _ _ q1480 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              let q1483 := Oom.L (q2 + 1)
                              have q1487 := fun (q1482 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1470 (Oom.dot (Int.negSucc 0) q1483 (Oom.dot (Int.negSucc 0) (Oom.L (low c.r)) Oom.dotZ)))))
                                (q1484 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (low c.r)) Oom.dotZ))) (q1485 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                (Int.negSucc 0) q1483 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1470 _ _ _ (@Oom.Order.step _ _ _ q1483 _ _ rfl) rfl) q1482) q1484 q1485
                              have q1488 := Oom.fuse_left _ _ _ _ _ _ q1474 (Oom.L (low c.r)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1489 := Oom.fuse_left _ _ _ _ _ _ q1488 q1483 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1490 := Oom.fuse_cancel _ _ _ _ _ _ q1489 q1470 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1491 := Oom.fuse_both _ _ _ _ _ _ q1490 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1492 := Oom.fuse_both _ _ _ _ _ _ q63 q69 (Int.ofNat 9991) (Int.ofNat 9) (Int.ofNat 10000) rfl
                              have q1493 := Oom.fuse_cancel _ _ _ _ _ _ q1492 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1494 := Oom.fuse_left _ _ _ _ _ _ q1493 (Oom.L (low c.r)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1495 := Oom.fuse_cancel _ _ _ _ _ _ q1494 q1483 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1496 := Oom.fuse_both _ _ _ _ _ _ q1495 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                              have q1498 := Oom.eq_le _ (low c.r) (@Eq.refl ℕ (c.r ^ shield 10000 :))
                              have q1500 := fun (q1497 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (low c.r)) (Oom.dot (Int.negSucc 0) (Oom.L (c.r ^ shield 10000)) Oom.dotZ))) :)) =>
                                Oom.Laws.L_leRow _ _ q1498 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1497)
                              have q1501 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                              have q1502 := Oom.fuse_left _ _ _ _ _ _ q1501 (Oom.L (c.r ^ shield 10000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1503 := Oom.fuse_cancel _ _ _ _ _ _ q1502 (Oom.L (low c.r)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1504 := Oom.fuse_both _ _ _ _ _ _ q1503 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1505 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                              have q1506 := Oom.fuse_right _ _ _ _ _ _ q564 q69 (Int.negSucc 9999) (Int.ofNat 1) rfl
                              have q1507 := Oom.fuse_left _ _ _ _ _ _ q1506 q839 (Int.negSucc 9999) (Int.negSucc 0) rfl
                              have q1508 := Oom.fuse_cancel _ _ _ _ _ _ q1507 (Oom.L (c.r ^ shield 10000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1509 := Oom.fuse_both _ _ _ _ _ _ q1508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1510 := Oom.fuse_neg _ _ _ _ _ _ q1509 rfl rfl rfl false false q898
                              have q1511 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (c.r ^ shield 10000)) (Oom.dot (Int.negSucc 9999) q839 Oom.dotZ))) :) _ q1505 q1510
                              have q1512 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                              have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q1512 (Oom.L (c.r ^ shield 10000) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1515 := Oom.fuse_pos _ _ _ _ _ _ q1514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1511)
                              have q1516 := Oom.fuse_neg _ _ _ _ _ _ q1504 rfl rfl rfl false false q1515
                              have q1517 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1500 q1516)
                              have q1518 := Oom.fuse_cancel _ _ _ _ _ _ q1512 (Oom.L (low c.r)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1519 := Oom.fuse_both _ _ _ _ _ _ q1518 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1520 := Oom.fuse_pos _ _ _ _ _ _ q1519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1517
                              have q1521 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (q2 + 1)))
                              have q1522 := Oom.fuse_right _ _ _ _ _ _ q57 q69 (Int.ofNat 9) (Int.negSucc 8) rfl
                              have q1523 := Oom.fuse_right _ _ _ _ _ _ q1522 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1524 := Oom.fuse_left _ _ _ _ _ _ q1523 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q1483 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1527 := Oom.fuse_cancel _ _ _ _ _ _ q63 q69 (Int.negSucc 8) (Int.ofNat 9) rfl
                              have q1528 := Oom.fuse_cancel _ _ _ _ _ _ q1527 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1528 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              let q1532 := Oom.L (x / c.r ^ 9)
                              have q1534 := fun (q1531 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) q1532 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ
                                (x / c.r ^ 9 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1532 _ _ _ rfl) q1531)
                              let q1536 := Oom.L (c.r ^ 9)
                              let q1538 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1536 Oom.dotZ)
                              have q1539 := Oom.Laws.L_div_lo _ _ _ (@Eq.refl ℕ (x / c.r ^ 9 :))
                              have q1541 := fun (q1535 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1532 (Oom.dot (Int.ofNat 1) q1536 (Oom.dot (Int.negSucc 0) (Oom.L x) Oom.dotZ)))))
                                (q1537 : Oom.Miss false q1538) => And.left q1539 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1532 _ _ _ (@Oom.Order.step _ _ _ q1536 _ _ rfl) rfl) q1535) q1537
                              have q1542 := Oom.fuse_cancel _ _ _ _ _ _ q1522 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1543 := Oom.fuse_left _ _ _ _ _ _ q1542 q1536 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1544 := Oom.fuse_cancel _ _ _ _ _ _ q1543 q1532 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1545 := Oom.fuse_both _ _ _ _ _ _ q1544 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1546 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                              have q1547 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
                              have q1548 := Oom.fuse_right _ _ _ _ _ _ q1547 q69 (Int.ofNat 9) (Int.negSucc 0) rfl
                              have q1549 := Oom.fuse_left _ _ _ _ _ _ q1548 q839 (Int.ofNat 9) (Int.ofNat 1) rfl
                              have q1550 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1536 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1551 := Oom.fuse_both _ _ _ _ _ _ q1550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1552 := Oom.fuse_neg _ _ _ _ _ _ q1551 rfl rfl rfl false false q858
                              have q1553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 1)
                              have q1554 := Oom.fuse_right _ _ _ _ _ _ q1553 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 8999999999999999999999999999999999999) rfl
                              have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1554 q69 (Int.negSucc 8) (Int.ofNat 1) rfl
                              have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1557 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000) (Int.ofNat 9000000000000000000000000000000000000000000000000000001)
                              have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q20 (Int.negSucc 8999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1559 := @Eq.refl ℤ (Int.negSucc 9000000000000000000000000000000000000000000000000000000)
                              have q1560 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1559
                              have q1561 := Oom.fuse_pos _ _ _ _ _ _ q1560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q618
                              have q1562 := Oom.fuse_pos _ _ _ _ _ _ q1556 rfl rfl rfl true _ q1561 q624
                              have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q1522 q1536 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1564 := Oom.fuse_both _ _ _ _ _ _ q1563 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q1565 := Oom.fuse_neg _ _ _ _ _ _ q1564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1562
                              have q1566 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1536 (Oom.dot (Int.ofNat 9) q839 Oom.dotZ)))) (Oom.Miss false q1538) _ q1546 q1552 q1565
                              have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1527 q1536 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1569 := Oom.fuse_pos _ _ _ _ _ _ q1568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1566)
                              have q1570 := Oom.fuse_neg _ _ _ _ _ _ q1545 rfl rfl rfl false false q1569
                              have q1571 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                              have q1572 := Oom.fuse_right _ _ _ _ _ _ q1547 q69 (Int.negSucc 8) (Int.ofNat 1) rfl
                              have q1573 := Oom.fuse_left _ _ _ _ _ _ q1572 q839 (Int.negSucc 8) (Int.negSucc 0) rfl
                              have q1574 := Oom.fuse_cancel _ _ _ _ _ _ q1573 q1536 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1575 := Oom.fuse_both _ _ _ _ _ _ q1574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1576 := Oom.fuse_neg _ _ _ _ _ _ q1575 rfl rfl rfl false false q898
                              have q1577 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1536 (Oom.dot (Int.negSucc 8) q839 Oom.dotZ)))) _ q1571 q1576
                              have q1578 := Oom.fuse_right _ _ _ _ _ _ q63 q69 (Int.negSucc 8) (Int.negSucc 8) rfl
                              have q1579 := Oom.fuse_cancel _ _ _ _ _ _ q1578 q1536 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1580 := Oom.fuse_both _ _ _ _ _ _ q1579 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q1581 := Oom.fuse_pos _ _ _ _ _ _ q1560 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q1582 := Oom.fuse_pos _ _ _ _ _ _ q1556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1581 q624
                              have q1583 := Oom.fuse_pos _ _ _ _ _ _ q1580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1582 (Oom.FM.Forward.toHolds _ _ q1577)
                              have q1584 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1532 (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 9) q69 Oom.dotZ))))) _ q1583
                              have q1585 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1541 q1570 q1584)
                              have q1586 := Oom.fuse_cancel _ _ _ _ _ _ q1528 q1532 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1587 := Oom.fuse_both _ _ _ _ _ _ q1586 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1588 := Oom.fuse_pos _ _ _ _ _ _ q1587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1585
                              have q1589 := Oom.fuse_left _ _ _ _ _ _ q1523 q1532 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1590 := Oom.fuse_cancel _ _ _ _ _ _ q1589 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1591 := Oom.fuse_both _ _ _ _ _ _ q1590 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1592 := Oom.fuse_neg _ _ _ _ _ _ q1591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1588
                              have q1593 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1534 q1592)
                              have q1594 := Oom.fuse_pos _ _ _ _ _ _ q1530 rfl rfl rfl true _ Oom.miss_zero q1593
                              have q1595 := Oom.fuse_neg _ _ _ _ _ _ q1526 rfl rfl rfl false false q1594
                              have q1596 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1483 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) _ q1521 q1595
                              have q1597 := Oom.fuse_pos _ _ _ _ _ _ q1496 rfl rfl rfl true _ q1520 (Oom.FM.Forward.toHolds _ _ q1596)
                              have q1598 := Oom.fuse_neg _ _ _ _ _ _ q1491 rfl rfl rfl false false q1597
                              have q1599 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000001)
                              have q1600 := Oom.fuse_cancel _ _ _ _ _ _ q1599 q20 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1601 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000)
                              have q1602 := Oom.fuse_both _ _ _ _ _ _ q1600 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1601
                              have q1603 := Oom.fuse_pos _ _ _ _ _ _ q1602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q1604 := Oom.fuse_right _ _ _ _ _ _ q643 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                              have q1605 := Oom.fuse_cancel _ _ _ _ _ _ q1604 q69 (Int.negSucc 9999) (Int.ofNat 1) rfl
                              have q1606 := Oom.fuse_both _ _ _ _ _ _ q1605 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1607 := Oom.fuse_pos _ _ _ _ _ _ q1606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1603 q624
                              have q1608 := Oom.fuse_right _ _ _ _ _ _ q63 q69 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 (Oom.L (low c.r)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q1611 := Oom.fuse_pos _ _ _ _ _ _ q1610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1607 q1517
                              let q1612 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1470 q375)
                              have q1613 := Oom.FM.Forward.constImp (Oom.Miss false q1612) _ q1611
                              have q1614 := Oom.fuse_right _ _ _ _ _ _ q63 q69 (Int.ofNat 9) (Int.ofNat 9) rfl
                              have q1615 := Oom.fuse_right _ _ _ _ _ _ q1614 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1616 := Oom.fuse_cancel _ _ _ _ _ _ q1615 q1483 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1617 := Oom.fuse_both _ _ _ _ _ _ q1616 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1618 := Oom.fuse_both _ _ _ _ _ _ q63 q69 (Int.ofNat 9) (Int.ofNat 4000) (Int.ofNat 4009) rfl
                              have q1619 := Oom.fuse_right _ _ _ _ _ _ q1618 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1620 := Oom.fuse_right _ _ _ _ _ _ q1619 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1621 := Oom.fuse_right _ _ _ _ _ _ q1620 q242 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q1622 := Oom.fuse_right _ _ _ _ _ _ q1621 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1623 := Oom.fuse_cancel _ _ _ _ _ _ q1622 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1624 := Oom.fuse_both _ _ _ _ _ _ q1623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1625 := Oom.fuse_left _ _ _ _ _ _ q63 q69 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                              have q1626 := Oom.fuse_left _ _ _ _ _ _ q1625 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1627 := Oom.fuse_left _ _ _ _ _ _ q1626 q207 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                              have q1628 := Oom.fuse_both _ _ _ _ _ _ q1627 q242 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                              have q1629 := Oom.fuse_cancel _ _ _ _ _ _ q1628 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1630 := Oom.fuse_both _ _ _ _ _ _ q1629 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1631 := Oom.fuse_left _ _ _ _ _ _ q253 q69 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                              have q1632 := Oom.fuse_left _ _ _ _ _ _ q1631 q151 (Int.ofNat 4) (Int.ofNat 4) rfl
                              have q1633 := Oom.fuse_both _ _ _ _ _ _ q1632 q207 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                              have q1634 := Oom.fuse_cancel _ _ _ _ _ _ q1633 q242 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1635 := Oom.fuse_both _ _ _ _ _ _ q1634 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1636 := Oom.fuse_left _ _ _ _ _ _ q218 q69 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                              have q1637 := Oom.fuse_both _ _ _ _ _ _ q1636 q151 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q220
                              have q1638 := Oom.fuse_cancel _ _ _ _ _ _ q1637 q207 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1639 := Oom.fuse_both _ _ _ _ _ _ q1638 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1640 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                                (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995991)
                              have q1641 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995990)
                              have q1642 := Oom.fuse_both _ _ _ _ _ _ q1640 q69 (Int.ofNat 4009) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q1641
                              have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1642 q151 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1645 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                              have q1646 := Oom.fuse_right _ _ _ _ _ _ q1645 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                              have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q1646 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1648 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1649 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                              have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1649 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q1652 := Oom.fuse_pos _ _ _ _ _ _ q1651 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q618
                              have q1653 := Oom.fuse_pos _ _ _ _ _ _ q1648 rfl rfl rfl false _ q1652 q624
                              have q1654 := Oom.fuse_pos _ _ _ _ _ _ q1644 rfl rfl rfl false _ q1653 q626
                              have q1655 := Oom.fuse_pos _ _ _ _ _ _ q1639 rfl rfl rfl false _ q1654 q628
                              have q1656 := Oom.fuse_pos _ _ _ _ _ _ q1635 rfl rfl rfl false _ q1655 q630
                              have q1657 := Oom.fuse_pos _ _ _ _ _ _ q1630 rfl rfl rfl false _ q1656 q632
                              have q1658 := Oom.fuse_pos _ _ _ _ _ _ q1624 rfl rfl rfl false _ q1657 q1407
                              have q1659 := Oom.fuse_pos _ _ _ _ _ _ q1617 rfl rfl rfl false _ q1658 (Oom.FM.Forward.toHolds _ _ q1596)
                              have q1660 := Oom.FM.Forward.constImp (Oom.Miss false q1612) _ q1659
                              have q1661 := Oom.FM.Forward.lift3 _ _ _ _ q1487 q1598 q1613 q1660
                              have q1662 := Oom.fuse_pos _ _ _ _ _ _ q1481 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1661)
                              have q1663 := Oom.fuse_neg _ _ _ _ _ _ q1477 rfl rfl rfl true true q1662
                              have q1664 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
                              have q1666 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                              have q1670 := fun (q1667 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 (Oom.dot (Int.ofNat 1) q1339 (Oom.dot (Int.ofNat 1) q1316 Oom.dotZ))))) (q1668 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1415 _ _ _
                                (@Oom.Order.step _ _ q1316 q1339 _ _ rfl) rfl) q1667) q1668
                              have q1672 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (rates m.shape.market + 1))
                              have q1675 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (aim c + (aim c + x)))
                              have q1676 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (aim c + x)))
                              let q1680 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L τ) (Oom.dot (Int.negSucc 0) q353 Oom.dotZ))
                              have q1686 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1687 := Oom.fuse_right _ _ _ _ _ _ q1686 q353 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1688 := Oom.fuse_cancel _ _ _ _ _ _ q1687 (Oom.L τ) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1689 := Oom.fuse_both _ _ _ _ _ _ q1688 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1692 := fun (q1679 : Oom.Miss false q1680 → False) (q1681 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L τ) (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ))) → False)
                                (q1682 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q353 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) => have q1684 := (fun (q1683 : Oom.Miss false q1680) => q1679 q1683 :);
                                have q1691 := (fun (q1685 : Oom.Holds false q1680) => have q1690 := (Oom.fuse_pos _ _ _ _ _ _ q1689 rfl rfl rfl false _ q1682 q1685 :); (q1681 q1690 :) :); (Oom.pivot _ _ q1684 q1691 :)
                              have q1695 := fun (q1693 : Oom.Miss false q1680) => Oom.Laws.L_leRow _ _ hN (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q353 _ _ _ rfl) q1693)
                              have q1696 := Oom.combine _ _ _ q1692 q1695 (Oom.Laws.L_leRow _ _ small)
                              have q1697 := Oom.fuse_right _ _ _ _ _ _ q57 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1698 := Oom.fuse_left _ _ _ _ _ _ q1697 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q1701 := Oom.fuse_cancel _ _ _ _ _ _ q63 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q1702 := Oom.fuse_cancel _ _ _ _ _ _ q1701 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q1703 := Oom.fuse_both _ _ _ _ _ _ q1702 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q1704 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                              have q1705 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)) :) q1704
                              have q1706 := Oom.fuse_pos _ _ _ _ _ _ q1703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1705
                              have q1707 := Oom.fuse_neg _ _ _ _ _ _ q1700 rfl rfl rfl false false q1706
                              have q1708 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _
                                (Scale.M_upper c)) q1707
                              have q1716 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                              have q1717 := fun (q1 : Nat.lt q3 q6) => have q1472 := (fun (q1469 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1451 (Oom.dot (Int.negSucc 0) q1470 Oom.dotZ)))) => And.left
                                (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1470 q1451 _ _ rfl) q1469) :); have q1665 := (Oom.combine _ _ _ q1468 (Oom.FM.Forward.lift1 _ _ q1472 q1663) q1664 :);
                                have q1671 := (Oom.combine _ _ _ q1432 (Oom.combine _ _ _ q1449 q1665 q1666) q1670 :); have q1673 := (Oom.combine _ _ _ q1337 (Oom.combine _ _ _ q1355 q1413 q1671) (And.left q1672) :);
                                have q1674 := (Oom.combine _ _ _ q1313 (Oom.Laws.L_leRow _ _ q1314) q1673 :); have q1677 := (Oom.combine _ _ _ q1273 (Oom.combine _ _ _ q1293 q1674 (And.left q1675)) q1676 :);
                                have q1678 := (Oom.combine _ _ _ q403 (Oom.FM.Forward.lift1 _ _ q406 q918) (Oom.combine _ _ _ q941 q1248 q1677) :); have q1709 := (Oom.combine _ _ _ q351 (Oom.combine _ _ _ q370 q1678 q1696) q1708 :);
                                have q1710 := (Oom.combine _ _ _ q320 (Oom.FM.Forward.lift1 _ _ q323 q333) q1709 :); have q1711 := (Oom.combine _ _ _ q262 (Oom.FM.Forward.lift1 _ _ q266 q298) q1710 :); have q1712 := (Oom.combine _ _ _ q227
                                (Oom.FM.Forward.lift1 _ _ q230 q240) q1711 :); have q1713 := (Oom.combine _ _ _ q169 (Oom.FM.Forward.lift1 _ _ q173 q205) q1712 :); have q1714 := (Oom.combine _ _ _ q112
                                (Oom.FM.Forward.lift1 _ _ q116 q149) q1713 :); have q1715 := (Oom.combine _ _ _ q53 (Oom.FM.Forward.lift1 _ _ q56 q67) q1714 :); (Oom.combine _ _ _ q18 q1715 q1716 :)
                              exact Nat.le_of_not_gt q1717)
      high := by unfold risk; (set_option backward.isDefEq.respectTransparency false in
                               let q2 := high c.r
                               let q3 := budget c x
                               let q4 := q2 * (q3 + 1)
                               let q5 := (rates m.shape.market + 1) * (2 * x)
                               let q6 := x + q5
                               let q7 := low c.r * q6
                               let q8 := Turn.goal c x + q7
                               have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 19990999999999999999999999999999999999999999999999999999995)
                               have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q16 := @Eq.refl ℤ (Int.negSucc 19990999999999999999999999999999999999999999999999999999994)
                               have q17 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.negSucc 19990999999999999999999999999999999999999999999999999999994) (Int.negSucc 0) q16
                               have q20 := fun (q9 : Oom.Miss true (Oom.dot (Int.negSucc 19990999999999999999999999999999999999999999999999999999994) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q10 : Oom.Miss false
                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) => have q12 := (fun (q11 : Oom.Miss true (Oom.dot
                                 (Int.negSucc 19990999999999999999999999999999999999999999999999999999994) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q9 q11 :); have q19 := (fun (q13 : Oom.Holds true (Oom.dot
                                 (Int.negSucc 19990999999999999999999999999999999999999999999999999999994) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :); (q10 q18 :) :); (Oom.pivot _ _ q12 q19 :)
                               let q22 := Oom.V c.M
                               let q23 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)
                               have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025991000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990999999999999999999999999999999999999999999999999999999)
                               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q22 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990999999999999999999999999999999999999)
                                 (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q30 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990999999999999999999999999999999999999999999999999999998)
                               have q31 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q30
                               have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19991000000000000000000000000000000000000) (Int.ofNat 19990999999999999999999999999999999999999999999999999999997)
                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q22 (Int.negSucc 19990999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q35 := @Eq.refl ℤ (Int.negSucc 19990999999999999999999999999999999999999999999999999999996)
                               have q36 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q35
                               have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000007995500000000000000000000000000000000000)
                                 (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000007995499999999999999999999999999999999999999999999999999999)
                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q22 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000007995499999999999999999999999999999999999)
                                 (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q40 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000007995499999999999999999999999999999999999999999999999999998)
                               have q41 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q40
                               have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19991000000000000000000000000000000000000) (Int.ofNat 1)
                               have q44 := Oom.fuse_left _ _ _ _ _ _ q43 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q22 (Int.negSucc 19990999999999999999999999999999999999999) (Int.ofNat 1) rfl
                               have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 5) (Int.negSucc 999999999999999999) (Int.negSucc 19990999999999999999999999999999999999999999999999999999994) rfl
                               have q48 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2599000000000000000000000000000000000000) (Int.ofNat 2598999999999999999999999999999999999999999999999999999999)
                               have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q22 (Int.negSucc 2598999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q50 := @Eq.refl ℤ (Int.negSucc 2598999999999999999999999999999999999999999999999999999998)
                               have q51 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q50
                               have q53 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 7497750000000000000000000000000000000000) (Int.ofNat 7497749999999999999999999999999999999999999999999999999999)
                               have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q22 (Int.negSucc 7497749999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q55 := @Eq.refl ℤ (Int.negSucc 7497749999999999999999999999999999999999999999999999999998)
                               have q56 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q55
                               have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19990999999999999999999999999999999999999) (Int.ofNat 19990999999999999999999999999999999999998999999999999999995)
                               have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q22 (Int.negSucc 19990999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q60 := @Eq.refl ℤ (Int.negSucc 19990999999999999999999999999999999999998999999999999999994)
                               have q61 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 5) (Int.negSucc 999999999999999999) (Int.negSucc 0) q60
                               have q65 := fun (q21 : Oom.Miss false q23 → False) (q24 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990999999999999999999999999999999999999) q22 Oom.dotZ)) → Oom.Miss true (Oom.dot
                                 (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 19990999999999999999999999999999999999999) q22 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000007995499999999999999999999999999999999999) q22 Oom.dotZ)) → Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 19990999999999999999999999999999999999999) q22 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 2598999999999999999999999999999999999999) q22 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 7497749999999999999999999999999999999999) q22 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 19990999999999999999999999999999999999998) q22 Oom.dotZ)) → False)
                                 (q25 : Oom.Miss true (Oom.dot (Int.negSucc 19990999999999999999999999999999999999999999999999999999994) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q63 := (fun
                                 (q27 : Oom.Holds false q23) => have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :);
                                 have q37 := (Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q47 := (Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ q25 q27 :);
                                 have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q57 := (Oom.fuse_pos _ _ _ _ _ _ q56
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); (q24 q32 q37 q42 q47 q52 q57 q62 :) :); (Oom.pivot _ _ (fun (q26 : Oom.Miss false q23) => q21 q26) q63 :)
                               have q68 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q22 _ _ rfl) q66)
                               have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               have q70 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                               have q73 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                               have q74 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q73)
                               have q75 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                               have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q74
                               have q79 := Oom.fuse_neg _ _ _ _ _ _ q72 rfl rfl rfl false false q78
                               let q81 := Oom.V c.R
                               let q82 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q81 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q22 Oom.dotZ))
                               let q84 := Oom.dot (Int.negSucc 19990) q81 Oom.dotZ
                               let q85 := Oom.dot (Int.ofNat 3) Oom.dotU q84
                               let q86 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 19990) q81 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
                               let q87 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2598) q81 Oom.dotZ)
                               let q88 := Oom.dot (Int.negSucc 29990) q81 Oom.dotZ
                               let q89 := Oom.dot (Int.ofNat 4) Oom.dotU q88
                               let q90 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 19990) q81 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))
                               have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025991) (Int.ofNat 1)
                               have q101 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990999999999999999999999999999999999999)
                               have q102 := Oom.fuse_right _ _ _ _ _ _ q100 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990999999999999999999999999999999999999) q101
                               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q81 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q106 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19991) (Int.ofNat 1)
                               have q107 := Oom.fuse_right _ _ _ _ _ _ q106 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19990999999999999999999999999999999999999) rfl
                               have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q81 (Int.negSucc 19990) (Int.ofNat 1) rfl
                               have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                               have q111 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000015991) (Int.ofNat 2)
                               have q112 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000015990999999999999999999999999999999999999)
                               have q113 := Oom.fuse_right _ _ _ _ _ _ q111 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000007995499999999999999999999999999999999999) q112
                               have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q81 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000015990) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 2))
                               have q117 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q118 := Oom.fuse_right _ _ _ _ _ _ q117 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19990999999999999999999999999999999999999) rfl
                               have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q81 (Int.negSucc 19990) (Int.ofNat 1) rfl
                               have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q122 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2599) (Int.ofNat 1)
                               have q123 := Oom.fuse_right _ _ _ _ _ _ q122 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 2598999999999999999999999999999999999999) rfl
                               have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q81 (Int.negSucc 2598) (Int.ofNat 1) rfl
                               have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q127 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 29991) (Int.ofNat 4)
                               have q128 := Oom.fuse_right _ _ _ _ _ _ q127 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 7497749999999999999999999999999999999999) rfl
                               have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q81 (Int.negSucc 29990) (Int.ofNat 1) rfl
                               have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 4))
                               have q132 := Oom.fuse_both _ _ _ _ _ _ q106 q22 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19990999999999999999999999999999999999998) rfl
                               have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q81 (Int.negSucc 19990) (Int.ofNat 1) rfl
                               have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q138 := fun (q80 : Oom.Miss false q82 → False) (q83 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990) q81 Oom.dotZ)) → Oom.Miss true q85 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
                                 (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000015990) q81 Oom.dotZ)) → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q89 → Oom.Miss true q90 → False)
                                 (q91 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990999999999999999999999999999999999999) q22 Oom.dotZ))) (q92 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 19990999999999999999999999999999999999999) q22 Oom.dotZ))) (q93 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000007995499999999999999999999999999999999999) q22 Oom.dotZ))) (q94 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 19990999999999999999999999999999999999999) q22 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q95 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 2598999999999999999999999999999999999999) q22 Oom.dotZ))) (q96 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 7497749999999999999999999999999999999999) q22 Oom.dotZ)))
                                 (q97 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 19990999999999999999999999999999999999998) q22 Oom.dotZ))) => have q136 := (fun (q99 : Oom.Holds false q82) =>
                                 have q105 := (Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ q91 q99 :); have q110 := (Oom.fuse_pos _ _ _ _ _ _ q109 rfl rfl rfl true _ q92 q99 :);
                                 have q116 := (Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl true _ q93 q99 :); have q121 := (Oom.fuse_pos _ _ _ _ _ _ q120 rfl rfl rfl true _ q94 q99 :);
                                 have q126 := (Oom.fuse_pos _ _ _ _ _ _ q125 rfl rfl rfl true _ q95 q99 :); have q131 := (Oom.fuse_pos _ _ _ _ _ _ q130 rfl rfl rfl true _ q96 q99 :); have q135 := (Oom.fuse_pos _ _ _ _ _ _ q134
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q97 q99 :); (q83 q105 q110 q116 q121 q126 q131 q135 :) :); (Oom.pivot _ _ (fun (q98 : Oom.Miss false q82) => q80 q98) q136 :)
                               let q140 := Oom.V (shield 1000000000000000000 * c.R0)
                               have q142 := fun (q139 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q81 (Oom.dot (Int.negSucc 0) q140 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q140 q81 _ _ rfl) q139)
                               have q143 := Oom.fuse_right _ _ _ _ _ _ q69 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q144 := Oom.fuse_left _ _ _ _ _ _ q143 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q81 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q147 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                               have q148 := Oom.fuse_right _ _ _ _ _ _ q147 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q140 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q154 := fun (q152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q152)
                               have q155 := Oom.fuse_right _ _ _ _ _ _ q69 q22 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q156 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q159 := Oom.fuse_cancel _ _ _ _ _ _ q75 q22 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q162 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q22 Oom.dotZ)))
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                               have q163 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q162
                               have q164 := Oom.fuse_neg _ _ _ _ _ _ q158 rfl rfl rfl false false q163
                               have q165 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q154 q164)
                               have q166 := Oom.fuse_cancel _ _ _ _ _ _ q159 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q165
                               have q169 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q168
                               have q170 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q169
                               have q171 := Oom.fuse_cancel _ _ _ _ _ _ q75 q22 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q140 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q170)
                               have q175 := Oom.fuse_neg _ _ _ _ _ _ q146 rfl rfl rfl false false q174
                               let q177 := Oom.V c.S
                               let q178 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q81 Oom.dotZ))
                               have q189 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                               have q190 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990)
                               have q191 := Oom.fuse_both _ _ _ _ _ _ q189 q81 (Int.negSucc 25990) (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990) q190
                               have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q177 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q195 := Oom.fuse_both _ _ _ _ _ _ q189 q81 (Int.negSucc 15990) (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000015990) rfl
                               have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q177 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q201 := fun (q176 : Oom.Miss false q178 → False) (q179 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q177
                                 (Oom.dot (Int.negSucc 25990) q81 Oom.dotZ))) → Oom.Miss true q85 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q177 (Oom.dot
                                 (Int.negSucc 15990) q81 Oom.dotZ))) → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q89 → Oom.Miss true q90 → False) (q180 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000025990) q81 Oom.dotZ))) (q181 : Oom.Miss true q85) (q182 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000015990) q81 Oom.dotZ))) (q183 : Oom.Miss true q86)
                                 (q184 : Oom.Miss true q87) (q185 : Oom.Miss true q89) (q186 : Oom.Miss true q90) => have q199 := (fun (q188 : Oom.Holds false q178) =>
                                 have q194 := (Oom.fuse_pos _ _ _ _ _ _ q193 rfl rfl rfl true _ q180 q188 :); have q198 := (Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q182 q188 :);
                                 (q179 q194 q181 q198 q183 q184 q185 q186 :) :); (Oom.pivot _ _ (fun (q187 : Oom.Miss false q178) => q176 q187) q199 :)
                               let q203 := Oom.V (shield 1000000000000000000 * c.dS)
                               have q205 := fun (q202 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 0) q203 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q203 q177 _ _ rfl) q202)
                               have q206 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q207 := Oom.fuse_left _ _ _ _ _ _ q206 q203 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q177 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q210 := Oom.fuse_right _ _ _ _ _ _ q147 q81 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q211 := Oom.fuse_left _ _ _ _ _ _ q210 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q203 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q216 := fun (q214 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q214)
                               have q217 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q218 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q221 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q224 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q81 Oom.dotZ)))
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                               have q225 := Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q224
                               have q226 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q225
                               have q227 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q216 q226)
                               have q228 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q227
                               have q231 := Oom.fuse_neg _ _ _ _ _ _ q213 rfl rfl rfl false false q230
                               have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q231
                               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
                               have q237 := Oom.fuse_neg _ _ _ _ _ _ q209 rfl rfl rfl false false q236
                               let q239 := Oom.V c.dp
                               let q240 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q239 (Oom.dot (Int.negSucc 999999999999999999) q177 Oom.dotZ))
                               let q242 := Oom.dot (Int.ofNat 4) q177 (Oom.dot (Int.negSucc 25990) q81 Oom.dotZ)
                               let q243 := Oom.dot (Int.ofNat 4) q177 (Oom.dot (Int.negSucc 15990) q81 Oom.dotZ)
                               have q253 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                               have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q81 (Int.negSucc 25990) (Int.negSucc 25990) (@Eq.refl ℤ (Int.negSucc 25990))
                               have q255 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                               have q256 := Oom.fuse_both _ _ _ _ _ _ q254 q177 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q255
                               have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q239 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                               have q260 := Oom.fuse_left _ _ _ _ _ _ q253 q81 (Int.negSucc 15990) (Int.negSucc 15990) rfl
                               have q261 := Oom.fuse_both _ _ _ _ _ _ q260 q177 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q255
                               have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q239 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q267 := fun (q238 : Oom.Miss false q240 → False) (q241 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q239 q242)) → Oom.Miss true q85 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q239 q243)) → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q89 → Oom.Miss true q90 → False) (q244 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q177 (Oom.dot (Int.negSucc 25990) q81 Oom.dotZ)))) (q245 : Oom.Miss true q85)
                                 (q246 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q177 (Oom.dot (Int.negSucc 15990) q81 Oom.dotZ))))
                                 (q247 : Oom.Miss true q86) (q248 : Oom.Miss true q87) (q249 : Oom.Miss true q89) (q250 : Oom.Miss true q90) => have q265 := (fun (q252 : Oom.Holds false q240) =>
                                 have q259 := (Oom.fuse_pos _ _ _ _ _ _ q258 rfl rfl rfl true _ q244 q252 :); have q264 := (Oom.fuse_pos _ _ _ _ _ _ q263 rfl rfl rfl true _ q246 q252 :); (q241 q259 q245 q264 q247 q248 q249 q250 :) :);
                                 (Oom.pivot _ _ (fun (q251 : Oom.Miss false q240) => q238 q251) q265 :)
                               have q270 := fun (q268 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q239 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q239 _ _ rfl) q268)
                               have q271 := Oom.fuse_right _ _ _ _ _ _ q69 q177 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q272 := Oom.fuse_left _ _ _ _ _ _ q271 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q239 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q275 := Oom.fuse_cancel _ _ _ _ _ _ q75 q177 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q278 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q177 Oom.dotZ)))
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                               have q279 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q278
                               have q280 := Oom.fuse_neg _ _ _ _ _ _ q274 rfl rfl rfl false false q279
                               let q282 := Oom.V c.dT
                               let q283 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q282 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q239 Oom.dotZ))
                               let q285 := Oom.dot (Int.negSucc 9999) q239 q242
                               let q286 := Oom.dot (Int.negSucc 9999) q239 q243
                               have q296 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                               have q297 := Oom.fuse_left _ _ _ _ _ _ q296 q81 (Int.negSucc 25990) (Int.negSucc 25990) rfl
                               have q298 := Oom.fuse_left _ _ _ _ _ _ q297 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q299 := Oom.fuse_both _ _ _ _ _ _ q298 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                               have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q282 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                               have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                               have q303 := Oom.fuse_left _ _ _ _ _ _ q296 q81 (Int.negSucc 15990) (Int.negSucc 15990) rfl
                               have q304 := Oom.fuse_left _ _ _ _ _ _ q303 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q305 := Oom.fuse_both _ _ _ _ _ _ q304 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q282 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                               have q311 := fun (q281 : Oom.Miss false q283 → False) (q284 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q282 q285)) → Oom.Miss true q85 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q282 q286)) → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q89 → Oom.Miss true q90 → False) (q287 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q239 q242))) (q288 : Oom.Miss true q85) (q289 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q239 q243))) (q290 : Oom.Miss true q86) (q291 : Oom.Miss true q87) (q292 : Oom.Miss true q89) (q293 : Oom.Miss true q90) =>
                                 have q309 := (fun (q295 : Oom.Holds false q283) => have q302 := (Oom.fuse_pos _ _ _ _ _ _ q301 rfl rfl rfl true _ q287 q295 :); have q308 := (Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ q289 q295 :);
                                 (q284 q302 q288 q308 q290 q291 q292 q293 :) :); (Oom.pivot _ _ (fun (q294 : Oom.Miss false q283) => q281 q294) q309 :)
                               let q313 := Oom.V (shield 1000000000000000000 * c.dJ)
                               have q315 := fun (q312 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q282 (Oom.dot (Int.negSucc 0) q313 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q313 q282 _ _ rfl) q312)
                               have q316 := Oom.fuse_right _ _ _ _ _ _ q69 q239 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q317 := Oom.fuse_left _ _ _ _ _ _ q316 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q282 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q320 := Oom.fuse_right _ _ _ _ _ _ q147 q239 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q321 := Oom.fuse_left _ _ _ _ _ _ q320 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q313 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q326 := fun (q324 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) =>
                                 Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q324)
                               have q327 := Oom.fuse_right _ _ _ _ _ _ q69 q239 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q328 := Oom.fuse_left _ _ _ _ _ _ q327 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q331 := Oom.fuse_cancel _ _ _ _ _ _ q75 q239 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q334 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q239 Oom.dotZ)))
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                               have q335 := Oom.fuse_pos _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q334
                               have q336 := Oom.fuse_neg _ _ _ _ _ _ q330 rfl rfl rfl false false q335
                               have q337 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q326 q336)
                               have q338 := Oom.fuse_cancel _ _ _ _ _ _ q331 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q340 := Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q337
                               have q341 := Oom.fuse_neg _ _ _ _ _ _ q323 rfl rfl rfl false false q340
                               have q342 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q313 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q341
                               have q343 := Oom.fuse_cancel _ _ _ _ _ _ q75 q239 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 q313 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q342)
                               have q347 := Oom.fuse_neg _ _ _ _ _ _ q319 rfl rfl rfl false false q346
                               let q349 := Oom.V c.h
                               let q350 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q349 (Oom.dot (Int.negSucc 999999999999999999) q282 Oom.dotZ))
                               let q352 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.negSucc 0) q282 q285))
                               let q353 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.negSucc 0) q282 q286))
                               have q363 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.negSucc 25990) (Int.negSucc 25990) rfl
                               have q364 := Oom.fuse_left _ _ _ _ _ _ q363 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q365 := Oom.fuse_left _ _ _ _ _ _ q364 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q366 := Oom.fuse_both _ _ _ _ _ _ q365 q282 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                               have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                               have q370 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.negSucc 15990) (Int.negSucc 15990) rfl
                               have q371 := Oom.fuse_left _ _ _ _ _ _ q370 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q372 := Oom.fuse_left _ _ _ _ _ _ q371 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q373 := Oom.fuse_both _ _ _ _ _ _ q372 q282 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                               have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                               have q379 := fun (q348 : Oom.Miss false q350 → False)
                                 (q351 : Oom.Miss true q352 → Oom.Miss true q85 → Oom.Miss true q353 → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q89 → Oom.Miss true q90 → False) (q354 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q282 q285))) (q355 : Oom.Miss true q85) (q356 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                 (Int.negSucc 1000000000000000000) q282 q286))) (q357 : Oom.Miss true q86) (q358 : Oom.Miss true q87) (q359 : Oom.Miss true q89) (q360 : Oom.Miss true q90) => have q377 := (fun
                                 (q362 : Oom.Holds false q350) => have q369 := (Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ q354 q362 :); have q376 := (Oom.fuse_pos _ _ _ _ _ _ q375 rfl rfl rfl true _ q356 q362 :);
                                 (q351 q369 q355 q376 q357 q358 q359 q360 :) :); (Oom.pivot _ _ (fun (q361 : Oom.Miss false q350) => q348 q361) q377 :)
                               have q382 := fun (q380 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q349 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q349 _ _ rfl) q380)
                               have q383 := Oom.fuse_right _ _ _ _ _ _ q69 q282 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q384 := Oom.fuse_left _ _ _ _ _ _ q383 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q349 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q387 := Oom.fuse_cancel _ _ _ _ _ _ q75 q282 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q390 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q282 Oom.dotZ)))
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                               have q391 := Oom.fuse_pos _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q390
                               have q392 := Oom.fuse_neg _ _ _ _ _ _ q386 rfl rfl rfl false false q391
                               let q394 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.M) q84)
                               have q406 := Oom.fuse_left _ _ _ _ _ _ q75 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q407 := Oom.fuse_right _ _ _ _ _ _ q406 q81 (Int.negSucc 19990) (Int.negSucc 19990) rfl
                               have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q412 := fun (q393 : Oom.Miss true q352 → Oom.Miss true q85 → Oom.Miss true q353 → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q89 → Oom.Miss true q394 → False) (q395 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))) → False) (q396 : Oom.Miss true q352) (q397 : Oom.Miss true q85) (q398 : Oom.Miss true q353)
                                 (q399 : Oom.Miss true q86) (q400 : Oom.Miss true q87) (q401 : Oom.Miss true q89) (q402 : Oom.Miss true q90) => have q404 := (fun (q403 : Oom.Miss true q394) => q393 q396 q397 q398 q399 q400 q401 q403 :);
                                 have q411 := (fun (q405 : Oom.Holds true q394) => have q410 := (Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl false _ q402 q405 :); (q395 q410 :) :); (Oom.pivot _ _ q404 q411 :)
                               let q414 := Oom.L (rates m.shape.market)
                               let q415 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q414 q84)
                               have q427 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.negSucc 19990) (Int.negSucc 19990) rfl
                               have q428 := Oom.fuse_left _ _ _ _ _ _ q427 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q414 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q433 := fun (q413 : Oom.Miss true q352 → Oom.Miss true q85 → Oom.Miss true q353 → Oom.Miss true q415 → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q89 → False) (q416 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ))) → False) (q417 : Oom.Miss true q352) (q418 : Oom.Miss true q85) (q419 : Oom.Miss true q353)
                                 (q420 : Oom.Miss true q86) (q421 : Oom.Miss true q87) (q422 : Oom.Miss true q89) (q423 : Oom.Miss true q394) => have q425 := (fun (q424 : Oom.Miss true q415) => q413 q417 q418 q419 q424 q420 q421 q422 :);
                                 have q432 := (fun (q426 : Oom.Holds true q415) => have q431 := (Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl false _ q423 q426 :); (q416 q431 :) :); (Oom.pivot _ _ q425 q432 :)
                               let q435 := Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.negSucc 0) q282 (Oom.dot (Int.negSucc 9999) q239 (Oom.dot (Int.ofNat 4) q177 (Oom.dot (Int.ofNat 4000) q81 Oom.dotZ))))
                               let q436 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) q435)
                               let q438 := Oom.dot (Int.negSucc 0) (Oom.L x) q88
                               let q439 := Oom.dot (Int.ofNat 1) Oom.dotU q438
                               let q440 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) q84)
                               have q450 := Oom.fuse_both _ _ _ _ _ _ q75 q81 (Int.negSucc 29990) (Int.ofNat 4000) (Int.negSucc 25990) rfl
                               have q451 := Oom.fuse_right _ _ _ _ _ _ q450 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q452 := Oom.fuse_right _ _ _ _ _ _ q451 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q453 := Oom.fuse_right _ _ _ _ _ _ q452 q282 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q454 := Oom.fuse_right _ _ _ _ _ _ q453 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                               have q458 := Oom.fuse_both _ _ _ _ _ _ q75 q81 (Int.negSucc 19990) (Int.ofNat 4000) (Int.negSucc 15990) rfl
                               have q459 := Oom.fuse_right _ _ _ _ _ _ q458 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q460 := Oom.fuse_right _ _ _ _ _ _ q459 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q461 := Oom.fuse_right _ _ _ _ _ _ q460 q282 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q462 := Oom.fuse_right _ _ _ _ _ _ q461 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                               have q466 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                               have q467 := Oom.fuse_both _ _ _ _ _ _ q466 q81 (Int.negSucc 29989) (Int.ofNat 4000) (Int.negSucc 2598) rfl
                               have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q177 (Int.negSucc 3) (Int.ofNat 4) rfl
                               have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q239 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 1) rfl
                               have q477 := fun (q434 : Oom.Miss false q436 → False) (q437 : Oom.Miss true q439 → Oom.Miss true q85 → Oom.Miss true q440 → Oom.Miss true q415 → Oom.Miss true q86 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q349 (Oom.dot (Int.ofNat 1) q282 (Oom.dot (Int.ofNat 10000) q239 (Oom.dot (Int.negSucc 3) q177 (Oom.dot
                                 (Int.negSucc 29989) q81 Oom.dotZ))))))) → Oom.Miss true q89 → False) (q441 : Oom.Miss true q352) (q442 : Oom.Miss true q85) (q443 : Oom.Miss true q353) (q444 : Oom.Miss true q415) (q445 : Oom.Miss true q86)
                                 (q446 : Oom.Miss true q87) (q447 : Oom.Miss true q89) => have q475 := (fun (q449 : Oom.Holds false q436) => have q457 := (Oom.fuse_pos _ _ _ _ _ _ q456 rfl rfl rfl true _ q441 q449 :);
                                 have q465 := (Oom.fuse_pos _ _ _ _ _ _ q464 rfl rfl rfl true _ q443 q449 :); have q474 := (Oom.fuse_pos _ _ _ _ _ _ q473 rfl rfl rfl true _ q446 q449 :); (q437 q457 q442 q465 q444 q445 q474 q447 :) :);
                                 (Oom.pivot _ _ (fun (q448 : Oom.Miss false q436) => q434 q448) q475 :)
                               have q480 := fun (q478 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.negSucc 0) (Oom.L (target c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ lo
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q478)
                               have q481 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.ofNat 4000) (Int.negSucc 3999) rfl
                               have q482 := Oom.fuse_right _ _ _ _ _ _ q481 q177 (Int.ofNat 4) (Int.negSucc 3) rfl
                               have q483 := Oom.fuse_right _ _ _ _ _ _ q482 q239 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q484 := Oom.fuse_right _ _ _ _ _ _ q483 q282 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q485 := Oom.fuse_right _ _ _ _ _ _ q484 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q486 := Oom.fuse_left _ _ _ _ _ _ q485 (Oom.L (target c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q489 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.negSucc 3999) (Int.ofNat 4000) rfl
                               have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 q177 (Int.negSucc 3) (Int.ofNat 4) rfl
                               have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q239 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q282 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 (Oom.L (target c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q497 := Oom.L (c.E / c.r ^ shield 4000)
                               have q499 := fun (q496 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (target c)) (Oom.dot (Int.negSucc 0) q497 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q497 _ _ _ rfl) q496)
                               let q501 := Oom.L (c.r ^ shield 4000)
                               let q502 := Oom.L c.E
                               let q504 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q501 Oom.dotZ)
                               have q505 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                               have q506 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q505)
                               have q507 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q505)
                               have q508 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q507)
                               have q509 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q505)
                               have q510 := Binary.div (Binary.mul (Binary.pow c.h q505) q508) (Binary.pow 4 q509)
                               have q511 := Binary.mul q506 (Oom.binary_eq _ _ (Scale.P_eq c) q510)
                               have q512 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q505)
                               have q514 := fun (q500 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q497 (Oom.dot (Int.ofNat 1) q501 (Oom.dot (Int.negSucc 0) q502 Oom.dotZ))))) (q503 : Oom.Miss false q504) =>
                                 Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q511) (Binary.pow (shield 4000) q512) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q497 _ _ _
                                 (@Oom.Order.step _ _ q502 q501 _ _ rfl) rfl) q500) q503
                               have q515 := Oom.fuse_left _ _ _ _ _ _ q485 q502 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q516 := Oom.fuse_left _ _ _ _ _ _ q515 q501 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q497 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q519 := Oom.fuse_left _ _ _ _ _ _ q489 q177 (Int.negSucc 3) (Int.negSucc 3) rfl
                               have q520 := Oom.fuse_left _ _ _ _ _ _ q519 q239 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                               have q521 := Oom.fuse_left _ _ _ _ _ _ q520 q282 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q522 := Oom.fuse_left _ _ _ _ _ _ q521 q349 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q523 := Oom.fuse_left _ _ _ _ _ _ q522 q502 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q501 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q526 := Oom.fuse_cancel _ _ _ _ _ _ q75 q177 (Int.negSucc 3) (Int.ofNat 4) rfl
                               have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q239 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q349 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q502 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q533 := Oom.L (c.T * c.P)
                               let q534 := Oom.dot (Int.negSucc 0) q533 Oom.dotZ
                               have q536 := fun (q532 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q502 q534))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q533 q502 _ q534 rfl) q532)
                               have q537 := Oom.fuse_right _ _ _ _ _ _ q69 q177 (Int.ofNat 4) (Int.negSucc 3) rfl
                               have q538 := Oom.fuse_right _ _ _ _ _ _ q537 q239 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q539 := Oom.fuse_right _ _ _ _ _ _ q538 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q540 := Oom.fuse_right _ _ _ _ _ _ q539 q349 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q541 := Oom.fuse_left _ _ _ _ _ _ q540 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q545 := Oom.L c.P
                               let q546 := Oom.L c.T
                               have q550 := fun (q544 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q533 (Oom.dot (Int.negSucc 0) q545 (Oom.dot (Int.negSucc 0) q546 Oom.dotZ))))) (q547 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q546 Oom.dotZ))) (q548 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q545 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q533 _ _ _ (@Oom.Order.step _ _ q546 q545 _ _ rfl) rfl) q544) q547 q548
                               have q551 := Oom.fuse_left _ _ _ _ _ _ q539 q546 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q552 := Oom.fuse_right _ _ _ _ _ _ q551 q349 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q553 := Oom.fuse_left _ _ _ _ _ _ q552 q545 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q533 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q556 := Oom.fuse_left _ _ _ _ _ _ q527 q282 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q557 := Oom.fuse_left _ _ _ _ _ _ q556 q546 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q349 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 q545 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q563 := fun (q561 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q546 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                 (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q546 _ _ rfl) q561)
                               have q564 := Oom.fuse_right _ _ _ _ _ _ q69 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q565 := Oom.fuse_left _ _ _ _ _ _ q564 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q568 := Oom.fuse_cancel _ _ _ _ _ _ q75 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q571 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                               have q572 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q282 Oom.dotZ)) :) q571
                               have q573 := Oom.fuse_pos _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q572
                               have q574 := Oom.fuse_neg _ _ _ _ _ _ q567 rfl rfl rfl false false q573
                               have q575 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q563 q574)
                               have q576 := Oom.fuse_cancel _ _ _ _ _ _ q568 q546 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q578 := Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q575
                               let q580 := 2 ^ c.h
                               let q581 := Oom.L (q580 * c.h / c.s ^ 4)
                               let q582 := Oom.dot (Int.negSucc 0) q581 Oom.dotZ
                               have q584 := fun (q579 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q545 q582))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q581 q545 _ q582 rfl) q579)
                               have q585 := Oom.fuse_right _ _ _ _ _ _ q538 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q586 := Oom.fuse_left _ _ _ _ _ _ q585 q581 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 q545 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q590 := Oom.L (c.s ^ 4)
                               let q591 := Oom.L (q580 * c.h)
                               let q592 := Oom.dot (Int.negSucc 0) q591 Oom.dotZ
                               let q594 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q590 Oom.dotZ)
                               have q596 := fun (q589 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q581 (Oom.dot (Int.ofNat 1) q590 q592)))) (q593 : Oom.Miss false q594) => Oom.Laws.L_div_exact _ _ _ rfl
                                 (Binary.mul (Binary.pow c.h q505) q508) (Binary.pow 4 q509) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q581 _ _ _ (@Oom.Order.step _ _ q591 q590 _ q592 rfl) rfl) q589) q593
                               have q597 := Oom.fuse_left _ _ _ _ _ _ q585 q591 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q590 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q581 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q601 := Oom.fuse_left _ _ _ _ _ _ q526 q239 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                               have q602 := Oom.fuse_left _ _ _ _ _ _ q601 q349 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q603 := Oom.fuse_left _ _ _ _ _ _ q602 q591 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q604 := Oom.fuse_cancel _ _ _ _ _ _ q603 q590 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q606 := Oom.fuse_cancel _ _ _ _ _ _ q75 q239 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q591 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q611 := Oom.L c.h
                               let q612 := Oom.dot (Int.negSucc 0) (Oom.L q580) Oom.dotZ
                               have q616 := fun (q610 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q591 (Oom.dot (Int.negSucc 0) q611 q612)))) (q613 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q612))
                                 (q614 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q611 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q591 _ _ _
                                 (@Oom.Order.step _ _ _ q611 _ q612 rfl) rfl) q610) q613 q614
                               have q617 := Oom.fuse_right _ _ _ _ _ _ q69 q239 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q618 := Oom.fuse_right _ _ _ _ _ _ q617 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q619 := Oom.fuse_left _ _ _ _ _ _ q618 (Oom.L q580) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q620 := Oom.fuse_left _ _ _ _ _ _ q619 q611 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q591 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q623 := Oom.fuse_left _ _ _ _ _ _ q606 q349 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q624 := Oom.fuse_left _ _ _ _ _ _ q623 (Oom.L q580) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q611 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q627 := Oom.fuse_cancel _ _ _ _ _ _ q75 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 (Oom.L q580) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q630 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q580) (Oom.dot (Int.negSucc 0) q349 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q580))
                               have q631 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q630
                               let q633 := Oom.L (c.p ^ shield 10000)
                               let q634 := Oom.dot (Int.negSucc 0) q633 Oom.dotZ
                               have q636 := fun (q632 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q611 q634))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q633 q611 _ q634 rfl) q632)
                               have q637 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                               have q638 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                               have q639 := Oom.fuse_right _ _ _ _ _ _ q638 q239 (Int.negSucc 9999) (Int.ofNat 1) rfl
                               have q640 := Oom.fuse_left _ _ _ _ _ _ q639 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                               have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 q633 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q645 := fun (q643 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                 (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q643)
                               have q646 := Oom.fuse_right _ _ _ _ _ _ q69 q239 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q647 := Oom.fuse_left _ _ _ _ _ _ q646 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q650 := Oom.fuse_cancel _ _ _ _ _ _ q75 q239 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q653 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                               have q654 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q239 Oom.dotZ)) :) q653
                               have q655 := Oom.fuse_pos _ _ _ _ _ _ q652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q654
                               have q656 := Oom.fuse_neg _ _ _ _ _ _ q649 rfl rfl rfl false false q655
                               have q657 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q645 q656)
                               have q658 := Oom.fuse_cancel _ _ _ _ _ _ q650 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q660 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q657
                               have q661 := Oom.fuse_neg _ _ _ _ _ _ q642 rfl rfl rfl false false q660
                               have q662 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q633 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q637 q661
                               have q663 := Oom.fuse_cancel _ _ _ _ _ _ q606 q633 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q665 := Oom.fuse_pos _ _ _ _ _ _ q664 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q662)
                               have q666 := Oom.fuse_left _ _ _ _ _ _ q617 q633 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q611 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q669 := Oom.fuse_neg _ _ _ _ _ _ q668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q665
                               have q670 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q636 q669)
                               have q671 := Oom.fuse_pos _ _ _ _ _ _ q626 rfl rfl rfl true _ q631 q670
                               have q672 := Oom.fuse_neg _ _ _ _ _ _ q622 rfl rfl rfl false false q671
                               have q673 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                               have q674 := Oom.fuse_right _ _ _ _ _ _ q673 q239 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                               have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q282 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q677 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                               have q678 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q679 := Oom.fuse_right _ _ _ _ _ _ q677 q177 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q678
                               have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 q239 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q682 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                               have q683 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q684 := Oom.fuse_right _ _ _ _ _ _ q682 q81 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q683
                               have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q177 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q687 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                               have q688 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q689 := Oom.fuse_right _ _ _ _ _ _ q687 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q688
                               have q690 := Oom.fuse_cancel _ _ _ _ _ _ q689 q81 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q691 := Oom.fuse_both _ _ _ _ _ _ q690 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q692 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q68 q79)
                               have q693 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q22 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q695 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q696 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q695
                               have q697 := Oom.fuse_pos _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q698 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q142 q175)
                               have q699 := Oom.fuse_pos _ _ _ _ _ _ q691 rfl rfl rfl false _ q697 q698
                               have q700 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q205 q237)
                               have q701 := Oom.fuse_pos _ _ _ _ _ _ q686 rfl rfl rfl false _ q699 q700
                               have q702 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q270 q280)
                               have q703 := Oom.fuse_pos _ _ _ _ _ _ q681 rfl rfl rfl false _ q701 q702
                               have q704 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q315 q347)
                               have q705 := Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl false _ q703 q704
                               have q706 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q382 q392)
                               have q707 := Oom.fuse_right _ _ _ _ _ _ q75 q282 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                               have q708 := Oom.fuse_cancel _ _ _ _ _ _ q707 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q710 := Oom.fuse_pos _ _ _ _ _ _ q709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q705 q706
                               have q711 := Oom.fuse_right _ _ _ _ _ _ q75 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 (Oom.L q580) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q714 := Oom.fuse_pos _ _ _ _ _ _ q713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q710 q630
                               let q715 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q591 (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.negSucc 9999) q239 Oom.dotZ)))
                               have q716 := Oom.FM.Forward.constImp (Oom.Miss false q715) _ q714
                               have q717 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                               have q718 := Oom.fuse_right _ _ _ _ _ _ q717 q177 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                               have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q239 (Int.negSucc 9999) (Int.ofNat 1) rfl
                               have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q721 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                               have q722 := Oom.fuse_right _ _ _ _ _ _ q721 q81 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                               have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 q177 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q725 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                               have q726 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q727 := Oom.fuse_right _ _ _ _ _ _ q725 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q726
                               have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 q81 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q730 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q22 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q732 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q733 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q732
                               have q734 := Oom.fuse_pos _ _ _ _ _ _ q733 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q735 := Oom.fuse_pos _ _ _ _ _ _ q729 rfl rfl rfl false _ q734 q698
                               have q736 := Oom.fuse_pos _ _ _ _ _ _ q724 rfl rfl rfl false _ q735 q700
                               have q737 := Oom.fuse_pos _ _ _ _ _ _ q720 rfl rfl rfl false _ q736 q702
                               have q738 := Oom.fuse_right _ _ _ _ _ _ q75 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q611 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q741 := Oom.fuse_pos _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q737 q670
                               have q742 := Oom.FM.Forward.constImp (Oom.Miss false q715) _ q741
                               have q743 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q616 q672 q716 q742)
                               have q744 := Oom.fuse_pos _ _ _ _ _ _ q609 rfl rfl rfl true _ Oom.miss_zero q743
                               have q745 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                               have q746 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                               have q747 := Oom.fuse_right _ _ _ _ _ _ q746 q177 (Int.ofNat 4) (Int.negSucc 0) rfl
                               have q748 := Oom.fuse_left _ _ _ _ _ _ q747 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                               have q749 := Oom.fuse_cancel _ _ _ _ _ _ q748 q590 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q751 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                               have q752 := Oom.fuse_right _ _ _ _ _ _ q69 q177 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q753 := Oom.fuse_left _ _ _ _ _ _ q752 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q756 := Oom.fuse_cancel _ _ _ _ _ _ q75 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q759 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                               have q760 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q177 Oom.dotZ)) :) q759
                               have q761 := Oom.fuse_pos _ _ _ _ _ _ q758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q760
                               have q762 := Oom.fuse_neg _ _ _ _ _ _ q755 rfl rfl rfl false false q761
                               have q763 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q751 q762
                               have q764 := Oom.fuse_cancel _ _ _ _ _ _ q756 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q766 := Oom.fuse_pos _ _ _ _ _ _ q765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q763)
                               have q767 := Oom.fuse_neg _ _ _ _ _ _ q750 rfl rfl rfl false false q766
                               have q768 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                               have q769 := Oom.fuse_right _ _ _ _ _ _ q768 q81 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                               have q770 := Oom.fuse_cancel _ _ _ _ _ _ q769 q177 (Int.negSucc 3) (Int.ofNat 1) rfl
                               have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q772 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 1)
                               have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                               have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q81 (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q776 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q777 := Oom.fuse_cancel _ _ _ _ _ _ q776 q22 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q778 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q779 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q778
                               have q780 := Oom.fuse_pos _ _ _ _ _ _ q779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q781 := Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl true _ q780 q698
                               have q782 := Oom.fuse_pos _ _ _ _ _ _ q771 rfl rfl rfl true _ q781 q700
                               have q783 := Oom.fuse_cancel _ _ _ _ _ _ q537 q590 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q785 := Oom.fuse_neg _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q782
                               have q786 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q590 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q594) _ q745 q767 q785
                               have q787 := Oom.fuse_pos _ _ _ _ _ _ q605 rfl rfl rfl true _ q744 (Oom.FM.Forward.toHolds _ _ q786)
                               have q788 := Oom.fuse_neg _ _ _ _ _ _ q600 rfl rfl rfl false false q787
                               have q789 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                               have q790 := Oom.fuse_right _ _ _ _ _ _ q746 q177 (Int.negSucc 3) (Int.ofNat 1) rfl
                               have q791 := Oom.fuse_left _ _ _ _ _ _ q790 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                               have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q590 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q796 := fun (q794 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                 (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q794)
                               have q797 := Oom.fuse_right _ _ _ _ _ _ q69 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q798 := Oom.fuse_left _ _ _ _ _ _ q797 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q799 := Oom.fuse_cancel _ _ _ _ _ _ q798 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q801 := Oom.fuse_cancel _ _ _ _ _ _ q75 q177 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q804 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                               have q805 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q177 Oom.dotZ)) :) q804
                               have q806 := Oom.fuse_pos _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q805
                               have q807 := Oom.fuse_neg _ _ _ _ _ _ q800 rfl rfl rfl false false q806
                               have q808 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q796 q807)
                               have q809 := Oom.fuse_cancel _ _ _ _ _ _ q801 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q811 := Oom.fuse_pos _ _ _ _ _ _ q810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q808
                               have q812 := Oom.fuse_neg _ _ _ _ _ _ q793 rfl rfl rfl false false q811
                               have q813 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q590 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q789 q812
                               have q814 := Oom.fuse_right _ _ _ _ _ _ q75 q177 (Int.negSucc 3) (Int.negSucc 3) rfl
                               have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q590 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q817 := Oom.fuse_pos _ _ _ _ _ _ q779 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q818 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q817 q698
                               have q819 := Oom.fuse_pos _ _ _ _ _ _ q771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q818 q700
                               have q820 := Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q819 (Oom.FM.Forward.toHolds _ _ q813)
                               let q821 := Oom.dot (Int.negSucc 9999) q239 (Oom.dot (Int.ofNat 4) q177 Oom.dotZ)
                               have q822 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q581 (Oom.dot (Int.negSucc 0) q349 q821)))) _ q820
                               have q823 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q596 q788 q822)
                               have q824 := Oom.fuse_cancel _ _ _ _ _ _ q527 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q581 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q826 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q827 := Oom.fuse_pos _ _ _ _ _ _ q826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q823
                               have q828 := Oom.fuse_neg _ _ _ _ _ _ q588 rfl rfl rfl false false q827
                               have q829 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q584 q828)
                               have q830 := Oom.fuse_pos _ _ _ _ _ _ q560 rfl rfl rfl true _ q578 q829
                               have q831 := Oom.fuse_neg _ _ _ _ _ _ q555 rfl rfl rfl false false q830
                               have q832 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                               have q833 := Oom.fuse_right _ _ _ _ _ _ q832 q177 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                               have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q239 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q836 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                               have q837 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q838 := Oom.fuse_right _ _ _ _ _ _ q836 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q837
                               have q839 := Oom.fuse_cancel _ _ _ _ _ _ q838 q81 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q841 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q842 := Oom.fuse_cancel _ _ _ _ _ _ q841 q22 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                 (@Eq.refl ℤ (Int.ofNat 0))
                               have q843 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q844 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q843
                               have q845 := Oom.fuse_pos _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q846 := Oom.fuse_pos _ _ _ _ _ _ q840 rfl rfl rfl false _ q845 q698
                               have q847 := Oom.fuse_right _ _ _ _ _ _ q677 q81 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                               have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q177 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q850 := Oom.fuse_pos _ _ _ _ _ _ q849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q846 q700
                               have q851 := Oom.fuse_pos _ _ _ _ _ _ q835 rfl rfl rfl false _ q850 q702
                               have q852 := Oom.fuse_right _ _ _ _ _ _ q75 q239 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q855 := Oom.fuse_pos _ _ _ _ _ _ q854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q851 q704
                               have q856 := Oom.fuse_right _ _ _ _ _ _ q75 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q857 := Oom.fuse_cancel _ _ _ _ _ _ q856 q546 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q858 := Oom.fuse_both _ _ _ _ _ _ q857 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q859 := Oom.fuse_pos _ _ _ _ _ _ q858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q855 q575
                               let q860 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q533 (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.negSucc 0) q282 q821)))
                               have q861 := Oom.FM.Forward.constImp (Oom.Miss false q860) _ q859
                               have q862 := Oom.fuse_right _ _ _ _ _ _ q75 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q863 := Oom.fuse_right _ _ _ _ _ _ q862 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q864 := Oom.fuse_right _ _ _ _ _ _ q863 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q545 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q867 := Oom.fuse_left _ _ _ _ _ _ q75 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q868 := Oom.fuse_left _ _ _ _ _ _ q867 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q869 := Oom.fuse_right _ _ _ _ _ _ q868 q282 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                               have q870 := Oom.fuse_cancel _ _ _ _ _ _ q869 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q872 := Oom.fuse_left _ _ _ _ _ _ q673 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q873 := Oom.fuse_both _ _ _ _ _ _ q872 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                               have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 q282 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q876 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                               have q877 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                               have q878 := Oom.fuse_both _ _ _ _ _ _ q876 q177 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q877
                               have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q239 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q881 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                               have q882 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                               have q883 := Oom.fuse_right _ _ _ _ _ _ q881 q81 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q882
                               have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 q177 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q885 := Oom.fuse_both _ _ _ _ _ _ q884 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q886 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                               have q887 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q888 := Oom.fuse_right _ _ _ _ _ _ q886 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q887
                               have q889 := Oom.fuse_cancel _ _ _ _ _ _ q888 q81 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q891 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q22 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q893 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q894 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q893
                               have q895 := Oom.fuse_pos _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q896 := Oom.fuse_pos _ _ _ _ _ _ q890 rfl rfl rfl false _ q895 q698
                               have q897 := Oom.fuse_pos _ _ _ _ _ _ q885 rfl rfl rfl false _ q896 q700
                               have q898 := Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl false _ q897 q702
                               have q899 := Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl false _ q898 q704
                               have q900 := Oom.fuse_pos _ _ _ _ _ _ q871 rfl rfl rfl false _ q899 q706
                               have q901 := Oom.fuse_pos _ _ _ _ _ _ q866 rfl rfl rfl false _ q900 q829
                               have q902 := Oom.FM.Forward.constImp (Oom.Miss false q860) _ q901
                               have q903 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q550 q831 q861 q902)
                               have q904 := Oom.fuse_cancel _ _ _ _ _ _ q529 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q905 := Oom.fuse_both _ _ _ _ _ _ q904 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q906 := Oom.fuse_pos _ _ _ _ _ _ q905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q903
                               have q907 := Oom.fuse_neg _ _ _ _ _ _ q543 rfl rfl rfl false false q906
                               have q908 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q536 q907)
                               have q909 := Oom.fuse_pos _ _ _ _ _ _ q531 rfl rfl rfl true _ Oom.miss_zero q908
                               have q910 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
                               have q911 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4000)
                               have q912 := Oom.fuse_right _ _ _ _ _ _ q911 q81 (Int.ofNat 4000) (Int.negSucc 0) rfl
                               let q913 := Oom.L c.r
                               have q914 := Oom.fuse_left _ _ _ _ _ _ q912 q913 (Int.ofNat 4000) (Int.ofNat 1) rfl
                               have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q501 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q917 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                               have q918 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q919 := Oom.fuse_left _ _ _ _ _ _ q918 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q913 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q922 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q923 := Oom.fuse_cancel _ _ _ _ _ _ q922 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q925 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                               have q926 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q81 Oom.dotZ)) :) q925
                               have q927 := Oom.fuse_pos _ _ _ _ _ _ q924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q926
                               have q928 := Oom.fuse_neg _ _ _ _ _ _ q921 rfl rfl rfl false false q927
                               have q929 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q913 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ q917 q928
                               have q930 := Oom.fuse_cancel _ _ _ _ _ _ q922 q913 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q932 := Oom.fuse_pos _ _ _ _ _ _ q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q929)
                               have q933 := Oom.fuse_neg _ _ _ _ _ _ q916 rfl rfl rfl false false q932
                               have q934 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000) (Int.ofNat 1)
                               have q935 := Oom.fuse_right _ _ _ _ _ _ q934 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999) rfl
                               have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 q81 (Int.negSucc 3999) (Int.ofNat 1) rfl
                               have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q938 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000001)
                               have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 q22 (Int.negSucc 3999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q940 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000)
                               have q941 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q940
                               have q942 := Oom.fuse_pos _ _ _ _ _ _ q941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q943 := Oom.fuse_pos _ _ _ _ _ _ q937 rfl rfl rfl true _ q942 q698
                               have q944 := Oom.fuse_cancel _ _ _ _ _ _ q481 q501 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q946 := Oom.fuse_neg _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q943
                               have q947 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q501 (Oom.dot (Int.ofNat 4000) q913 Oom.dotZ)))) (Oom.Miss false q504) _ q910 q933 q946
                               have q948 := Oom.fuse_pos _ _ _ _ _ _ q525 rfl rfl rfl true _ q909 (Oom.FM.Forward.toHolds _ _ q947)
                               have q949 := Oom.fuse_neg _ _ _ _ _ _ q518 rfl rfl rfl false false q948
                               have q950 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 4000 :)) _ (shield_eq 4000) (@Eq.refl Bool true)
                               have q951 := Oom.fuse_right _ _ _ _ _ _ q911 q81 (Int.negSucc 3999) (Int.ofNat 1) rfl
                               have q952 := Oom.fuse_left _ _ _ _ _ _ q951 q913 (Int.negSucc 3999) (Int.negSucc 0) rfl
                               have q953 := Oom.fuse_cancel _ _ _ _ _ _ q952 q501 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q954 := Oom.fuse_both _ _ _ _ _ _ q953 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q957 := fun (q955 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q913 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                 (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q913 _ _ rfl) q955)
                               have q958 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q959 := Oom.fuse_left _ _ _ _ _ _ q958 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q913 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q962 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q964 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q965 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                               have q966 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) q81 Oom.dotZ)) :) q965
                               have q967 := Oom.fuse_pos _ _ _ _ _ _ q964 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q966
                               have q968 := Oom.fuse_neg _ _ _ _ _ _ q961 rfl rfl rfl false false q967
                               have q969 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q957 q968)
                               have q970 := Oom.fuse_cancel _ _ _ _ _ _ q962 q913 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q972 := Oom.fuse_pos _ _ _ _ _ _ q971 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q969
                               have q973 := Oom.fuse_neg _ _ _ _ _ _ q954 rfl rfl rfl false false q972
                               have q974 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q501 (Oom.dot (Int.negSucc 3999) q913 Oom.dotZ)))) _ q950 q973
                               have q975 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.negSucc 3999) (Int.negSucc 3999) rfl
                               have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 q501 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q978 := Oom.fuse_pos _ _ _ _ _ _ q941 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q979 := Oom.fuse_pos _ _ _ _ _ _ q937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q978 q698
                               have q980 := Oom.fuse_pos _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q979 (Oom.FM.Forward.toHolds _ _ q974)
                               have q981 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q497 q435))) _ q980
                               have q982 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q514 q949 q981)
                               have q983 := Oom.fuse_cancel _ _ _ _ _ _ q493 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q985 := Oom.fuse_pos _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q982
                               have q986 := Oom.fuse_left _ _ _ _ _ _ q485 q497 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q987 := Oom.fuse_cancel _ _ _ _ _ _ q986 (Oom.L (target c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q989 := Oom.fuse_neg _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q985
                               have q990 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q499 q989)
                               have q991 := Oom.fuse_pos _ _ _ _ _ _ q495 rfl rfl rfl true _ Oom.miss_zero q990
                               have q992 := Oom.fuse_neg _ _ _ _ _ _ q488 rfl rfl rfl false false q991
                               let q994 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (aim c)) (Oom.dot (Int.ofNat 1) q349 (Oom.dot (Int.ofNat 1) q282 (Oom.dot (Int.ofNat 10000) q239 (Oom.dot (Int.negSucc 3) q177
                                 (Oom.dot (Int.ofNat 1) q81 Oom.dotZ))))))
                               let q996 := Oom.dot (Int.ofNat 1) (Oom.L (aim c)) q438
                               have q1006 := Oom.fuse_both _ _ _ _ _ _ q75 q81 (Int.negSucc 29990) (Int.ofNat 1) (Int.negSucc 29989) rfl
                               have q1007 := Oom.fuse_right _ _ _ _ _ _ q1006 q177 (Int.negSucc 3) (Int.negSucc 3) rfl
                               have q1008 := Oom.fuse_right _ _ _ _ _ _ q1007 q239 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                               have q1009 := Oom.fuse_right _ _ _ _ _ _ q1008 q282 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1010 := Oom.fuse_right _ _ _ _ _ _ q1009 q349 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1011 := Oom.fuse_left _ _ _ _ _ _ q1010 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 (Oom.L (aim c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 4) (Int.ofNat 6) (Int.ofNat 10) rfl
                               have q1017 := fun (q993 : Oom.Miss false q994 → False) (q995 : Oom.Miss true q439 → Oom.Miss true q85 → Oom.Miss true q440 → Oom.Miss true q415 → Oom.Miss true q86 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 4) Oom.dotU q996) → Oom.Miss true q89 → False) (q997 : Oom.Miss true q439) (q998 : Oom.Miss true q85) (q999 : Oom.Miss true q440) (q1000 : Oom.Miss true q415) (q1001 : Oom.Miss true q86)
                                 (q1002 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 1) q349 (Oom.dot (Int.ofNat 1) q282 (Oom.dot (Int.ofNat 10000) q239 (Oom.dot
                                 (Int.negSucc 3) q177 (Oom.dot (Int.negSucc 29989) q81 Oom.dotZ)))))))) (q1003 : Oom.Miss true q89) => have q1015 := (fun (q1005 : Oom.Holds false q994) =>
                                 have q1014 := (Oom.fuse_pos _ _ _ _ _ _ q1013 rfl rfl rfl true _ q1002 q1005 :); (q995 q997 q998 q999 q1000 q1001 q1014 q1003 :) :); (Oom.pivot _ _ (fun (q1004 : Oom.Miss false q994) => q993 q1004) q1015 :)
                               have q1018 := Oom.eq_le (aim c) _ (@Eq.refl ℕ (64 * c.r * c.E))
                               have q1019 := Oom.fuse_right _ _ _ _ _ _ q918 q177 (Int.negSucc 3) (Int.ofNat 4) rfl
                               have q1020 := Oom.fuse_right _ _ _ _ _ _ q1019 q239 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q1021 := Oom.fuse_right _ _ _ _ _ _ q1020 q282 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1022 := Oom.fuse_right _ _ _ _ _ _ q1021 q349 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               let q1023 := Oom.L (64 * c.r * c.E)
                               have q1024 := Oom.fuse_left _ _ _ _ _ _ q1022 q1023 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 (Oom.L (aim c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) rfl
                               have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q922 q177 (Int.ofNat 4) (Int.negSucc 3) rfl
                               have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q239 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q1028 q282 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q349 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q1030 q1023 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1032 := Oom.fuse_both _ _ _ _ _ _ q1031 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                               have q1033 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (64 * c.r * c.E))
                               let q1034 := Oom.L (64 * c.r)
                               have q1035 := Oom.fuse_left _ _ _ _ _ _ q1022 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1036 := Oom.fuse_left _ _ _ _ _ _ q1035 q1034 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1037 := Oom.fuse_cancel _ _ _ _ _ _ q1036 q1023 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1038 := Oom.fuse_both _ _ _ _ _ _ q1037 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                               have q1039 := Oom.fuse_left _ _ _ _ _ _ q922 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1040 := Oom.fuse_left _ _ _ _ _ _ q1039 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1041 := Oom.fuse_left _ _ _ _ _ _ q1040 q282 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1042 := Oom.fuse_left _ _ _ _ _ _ q1041 q349 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1043 := Oom.fuse_left _ _ _ _ _ _ q1042 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q1034 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1045 := Oom.fuse_both _ _ _ _ _ _ q1044 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                               have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q75 q177 (Int.ofNat 4) (Int.negSucc 3) rfl
                               have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q239 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q1048 q349 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q1049 q502 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1052 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                               have q1053 := Oom.fuse_right _ _ _ _ _ _ q69 q177 (Int.negSucc 3) (Int.ofNat 4) rfl
                               have q1054 := Oom.fuse_right _ _ _ _ _ _ q1053 q239 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q1055 := Oom.fuse_right _ _ _ _ _ _ q1054 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1056 := Oom.fuse_right _ _ _ _ _ _ q1055 q349 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1057 := Oom.fuse_left _ _ _ _ _ _ q1056 q533 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q502 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1062 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                               have q1064 := fun (q1060 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q533 (Oom.dot (Int.ofNat 1) q545 (Oom.dot (Int.ofNat 1) q546 Oom.dotZ))))) (q1061 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU q534)) => And.left q1062 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q533 _ _ _ (@Oom.Order.step _ _ q546 q545 _ _ rfl) rfl) q1060) q1061
                               have q1065 := Oom.fuse_left _ _ _ _ _ _ q1055 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1066 := Oom.fuse_right _ _ _ _ _ _ q1065 q349 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1067 := Oom.fuse_left _ _ _ _ _ _ q1066 q545 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q533 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1070 := Oom.fuse_left _ _ _ _ _ _ q1047 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1071 := Oom.fuse_left _ _ _ _ _ _ q1070 q546 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q349 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q545 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1075 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                               have q1076 := Oom.fuse_right _ _ _ _ _ _ q69 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1077 := Oom.fuse_left _ _ _ _ _ _ q1076 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q546 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q75 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1081 := Oom.fuse_cancel _ _ _ _ _ _ q1080 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1082 := Oom.fuse_both _ _ _ _ _ _ q1081 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1083 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                               have q1084 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q282 Oom.dotZ)) :) q1083
                               have q1085 := Oom.fuse_pos _ _ _ _ _ _ q1082 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1084
                               have q1086 := Oom.fuse_neg _ _ _ _ _ _ q1079 rfl rfl rfl false false q1085
                               have q1087 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q546 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q1075 q1086
                               have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1080 q546 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1087)
                               have q1091 := Oom.fuse_right _ _ _ _ _ _ q1054 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1092 := Oom.fuse_left _ _ _ _ _ _ q1091 q581 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q545 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1098 := fun (q1095 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q581 (Oom.dot (Int.negSucc 0) q590 (Oom.dot (Int.ofNat 1) q591 Oom.dotZ))))) (q1096 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU q582)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q581 _ _ _ (@Oom.Order.step _ _ q591 q590 _ _ rfl) rfl) q1095) q1096
                               have q1099 := Oom.fuse_left _ _ _ _ _ _ q1091 q591 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1100 := Oom.fuse_left _ _ _ _ _ _ q1099 q590 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1100 q581 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1103 := Oom.fuse_left _ _ _ _ _ _ q1046 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1104 := Oom.fuse_left _ _ _ _ _ _ q1103 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1105 := Oom.fuse_left _ _ _ _ _ _ q1104 q591 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1105 q590 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1108 := Oom.fuse_cancel _ _ _ _ _ _ q75 q239 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q591 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1114 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q580 * c.h))
                               have q1116 := fun (q1112 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 (Oom.dot (Int.ofNat 1) q611 (Oom.dot (Int.ofNat 1) (Oom.L q580) Oom.dotZ))))) (q1113 : Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU q592)) => And.left q1114 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q591 _ _ _ (@Oom.Order.step _ _ _ q611 _ _ rfl) rfl) q1112) q1113
                               have q1117 := Oom.fuse_right _ _ _ _ _ _ q69 q239 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               have q1118 := Oom.fuse_right _ _ _ _ _ _ q1117 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1119 := Oom.fuse_left _ _ _ _ _ _ q1118 (Oom.L q580) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1120 := Oom.fuse_left _ _ _ _ _ _ q1119 q611 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1121 := Oom.fuse_cancel _ _ _ _ _ _ q1120 q591 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1122 := Oom.fuse_both _ _ _ _ _ _ q1121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1123 := Oom.fuse_left _ _ _ _ _ _ q1108 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1124 := Oom.fuse_left _ _ _ _ _ _ q1123 (Oom.L q580) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q611 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q75 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1127 (Oom.L q580) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1130 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q580) (Oom.dot (Int.ofNat 1) q349 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q580))
                               have q1131 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1130
                               have q1132 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                               have q1133 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                               have q1134 := Oom.fuse_right _ _ _ _ _ _ q638 q239 (Int.ofNat 10000) (Int.negSucc 0) rfl
                               have q1135 := Oom.fuse_left _ _ _ _ _ _ q1134 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                               have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 q633 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1138 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                               have q1139 := Oom.fuse_right _ _ _ _ _ _ q69 q239 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1140 := Oom.fuse_left _ _ _ _ _ _ q1139 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q1140 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1142 := Oom.fuse_both _ _ _ _ _ _ q1141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q75 q239 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1146 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                               have q1147 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q239 Oom.dotZ)) :) q1146
                               have q1148 := Oom.fuse_pos _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1147
                               have q1149 := Oom.fuse_neg _ _ _ _ _ _ q1142 rfl rfl rfl false false q1148
                               have q1150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q1138 q1149
                               have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1143 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1153 := Oom.fuse_pos _ _ _ _ _ _ q1152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1150)
                               have q1154 := Oom.fuse_neg _ _ _ _ _ _ q1137 rfl rfl rfl false false q1153
                               have q1155 := Oom.fuse_pos _ _ _ _ _ _ q720 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q178 _ q724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q82 _ q729
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q23 _ q733 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                 (Int.negSucc 0) rfl) q692) q698) q700) q702
                               have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q633 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1158 := Oom.fuse_neg _ _ _ _ _ _ q1157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1155
                               have q1159 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q633 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU q634)) _ q1133 q1154 q1158
                               have q1160 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q633 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1161 := Oom.fuse_both _ _ _ _ _ _ q1160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1162 := Oom.fuse_pos _ _ _ _ _ _ q1161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1159)
                               have q1163 := Oom.fuse_left _ _ _ _ _ _ q1117 q633 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q611 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1165 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1166 := Oom.fuse_neg _ _ _ _ _ _ q1165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1162
                               have q1167 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q611 (Oom.dot (Int.ofNat 1) q633 Oom.dotZ)))) _ q1132 q1166
                               have q1168 := Oom.fuse_pos _ _ _ _ _ _ q1126 rfl rfl rfl true _ q1131 (Oom.FM.Forward.toHolds _ _ q1167)
                               have q1169 := Oom.fuse_neg _ _ _ _ _ _ q1122 rfl rfl rfl false false q1168
                               have q1170 := Oom.fuse_left _ _ _ _ _ _ q75 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1171 := Oom.fuse_right _ _ _ _ _ _ q1170 q282 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                               have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1174 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                               have q1175 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                               have q1176 := Oom.fuse_right _ _ _ _ _ _ q1174 q81 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) q1175
                               have q1177 := Oom.fuse_cancel _ _ _ _ _ _ q1176 q177 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1178 := Oom.fuse_both _ _ _ _ _ _ q1177 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1179 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                               have q1180 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q1181 := Oom.fuse_right _ _ _ _ _ _ q1179 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1180
                               have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1181 q81 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1184 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q22
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1186 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q1187 := Oom.fuse_both _ _ _ _ _ _ q1185 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1186
                               have q1188 := Oom.fuse_pos _ _ _ _ _ _ q1187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q1189 := Oom.fuse_pos _ _ _ _ _ _ q1183 rfl rfl rfl true _ q1188 q698
                               have q1190 := Oom.fuse_pos _ _ _ _ _ _ q1178 rfl rfl rfl true _ q1189 q700
                               have q1191 := Oom.fuse_right _ _ _ _ _ _ q876 q177 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) rfl
                               have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 q239 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1193 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1194 := Oom.fuse_pos _ _ _ _ _ _ q1193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1190 q702
                               have q1195 := Oom.fuse_both _ _ _ _ _ _ q673 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                               have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q1195 q282 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1197 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1198 := Oom.fuse_pos _ _ _ _ _ _ q1197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1194 q704
                               have q1199 := Oom.fuse_pos _ _ _ _ _ _ q1173 rfl rfl rfl true _ q1198 q706
                               have q1200 := Oom.fuse_cancel _ _ _ _ _ _ q1118 q591 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1201 := Oom.fuse_both _ _ _ _ _ _ q1200 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1202 := Oom.fuse_neg _ _ _ _ _ _ q1201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1199
                               have q1203 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1116 q1169 q1202)
                               have q1204 := Oom.fuse_pos _ _ _ _ _ _ q1111 rfl rfl rfl true _ Oom.miss_zero q1203
                               have q1205 := Oom.fuse_pos _ _ _ _ _ _ q1107 rfl rfl rfl true _ q1204 (Oom.FM.Forward.toHolds _ _ q813)
                               have q1206 := Oom.fuse_neg _ _ _ _ _ _ q1102 rfl rfl rfl false false q1205
                               have q1207 := Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q178 _ q885 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q82 _ q890
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q23 _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                 (Int.negSucc 0) rfl) q692) q698) q700) q702
                               have q1208 := Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl true _ q1207 q704
                               have q1209 := Oom.fuse_pos _ _ _ _ _ _ q871 rfl rfl rfl true _ q1208 q706
                               have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1091 q581 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1212 := Oom.fuse_neg _ _ _ _ _ _ q1211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1209
                               have q1213 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1098 q1206 q1212)
                               have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q581 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1216 := Oom.fuse_both _ _ _ _ _ _ q1215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1217 := Oom.fuse_pos _ _ _ _ _ _ q1216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1213
                               have q1218 := Oom.fuse_neg _ _ _ _ _ _ q1094 rfl rfl rfl false false q1217
                               have q1219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q545 (Oom.dot (Int.ofNat 1) q581 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                 (Scale.P_eq c))) q1218
                               have q1220 := Oom.fuse_pos _ _ _ _ _ _ q1074 rfl rfl rfl true _ q1090 (Oom.FM.Forward.toHolds _ _ q1219)
                               have q1221 := Oom.fuse_neg _ _ _ _ _ _ q1069 rfl rfl rfl false false q1220
                               have q1222 := Oom.fuse_left _ _ _ _ _ _ q296 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1223 := Oom.fuse_both _ _ _ _ _ _ q1222 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                               have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1223 q282 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1226 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                               have q1227 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                               have q1228 := Oom.fuse_right _ _ _ _ _ _ q1226 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1227
                               have q1229 := Oom.fuse_cancel _ _ _ _ _ _ q1228 q81 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q1230 := Oom.fuse_both _ _ _ _ _ _ q1229 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1231 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q1232 := Oom.fuse_cancel _ _ _ _ _ _ q1231 q22
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1233 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q1234 := Oom.fuse_both _ _ _ _ _ _ q1232 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1233
                               have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q1236 := Oom.fuse_pos _ _ _ _ _ _ q1230 rfl rfl rfl true _ q1235 q698
                               have q1237 := Oom.fuse_right _ _ _ _ _ _ q189 q81 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) rfl
                               have q1238 := Oom.fuse_cancel _ _ _ _ _ _ q1237 q177 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1239 := Oom.fuse_both _ _ _ _ _ _ q1238 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1240 := Oom.fuse_pos _ _ _ _ _ _ q1239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1236 q700
                               have q1241 := Oom.fuse_both _ _ _ _ _ _ q253 q177 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) rfl
                               have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1241 q239 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1244 := Oom.fuse_pos _ _ _ _ _ _ q1243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1240 q702
                               have q1245 := Oom.fuse_pos _ _ _ _ _ _ q1225 rfl rfl rfl true _ q1244 q704
                               have q1246 := Oom.fuse_both _ _ _ _ _ _ q868 q282 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                               have q1247 := Oom.fuse_cancel _ _ _ _ _ _ q1246 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1248 := Oom.fuse_both _ _ _ _ _ _ q1247 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1249 := Oom.fuse_pos _ _ _ _ _ _ q1248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1245 q706
                               have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1251 := Oom.fuse_both _ _ _ _ _ _ q1250 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1252 := Oom.fuse_neg _ _ _ _ _ _ q1251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1249
                               have q1253 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1064 q1221 q1252)
                               have q1254 := Oom.fuse_cancel _ _ _ _ _ _ q1049 q533 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1255 := Oom.fuse_both _ _ _ _ _ _ q1254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1256 := Oom.fuse_pos _ _ _ _ _ _ q1255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1253
                               have q1257 := Oom.fuse_neg _ _ _ _ _ _ q1059 rfl rfl rfl false false q1256
                               have q1258 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 (Oom.dot (Int.ofNat 1) q533 Oom.dotZ)))) _ q1052 q1257
                               have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1051 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1258)
                               have q1260 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (64 * c.r))
                               have q1261 := Oom.fuse_left _ _ _ _ _ _ q918 q913 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1262 := Oom.fuse_left _ _ _ _ _ _ q1261 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1263 := Oom.fuse_cancel _ _ _ _ _ _ q1262 q1034 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1264 := Oom.fuse_both _ _ _ _ _ _ q1263 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                               have q1265 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1266 := Oom.fuse_left _ _ _ _ _ _ q1265 q913 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1267 := Oom.fuse_cancel _ _ _ _ _ _ q1266 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1268 := Oom.fuse_both _ _ _ _ _ _ q1267 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1269 := Oom.fuse_pos _ _ _ _ _ _ q1268 rfl rfl rfl true _ q932 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 64 rfl 6 (@Eq.refl Bool true)))
                               have q1270 := Oom.fuse_neg _ _ _ _ _ _ q1264 rfl rfl rfl false false q1269
                               have q1271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000007)
                               have q1272 := Oom.fuse_cancel _ _ _ _ _ _ q1271 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1273 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000006)
                               have q1274 := Oom.fuse_both _ _ _ _ _ _ q1272 Oom.dotU (Int.negSucc 6) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1273
                               have q1275 := Oom.fuse_pos _ _ _ _ _ _ q1274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q1276 := Oom.fuse_right _ _ _ _ _ _ q75 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q1276 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q1279 := Oom.fuse_pos _ _ _ _ _ _ q1278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1275 q698
                               have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q918 q1034 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1281 := Oom.fuse_both _ _ _ _ _ _ q1280 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
                               have q1282 := Oom.fuse_neg _ _ _ _ _ _ q1281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1279
                               have q1283 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot (Int.ofNat 1) (Oom.L 64) (Oom.dot (Int.ofNat 1) q913 Oom.dotZ))))) (Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 Oom.dotZ))) _ (And.left q1260) q1270 q1282
                               have q1284 := Oom.fuse_pos _ _ _ _ _ _ q1045 rfl rfl rfl true _ q1259 (Oom.FM.Forward.toHolds _ _ q1283)
                               have q1285 := Oom.fuse_neg _ _ _ _ _ _ q1038 rfl rfl rfl false false q1284
                               have q1286 := Oom.fuse_left _ _ _ _ _ _ q1265 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1287 := Oom.fuse_left _ _ _ _ _ _ q1286 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1288 := Oom.fuse_both _ _ _ _ _ _ q1287 q282 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                               have q1289 := Oom.fuse_cancel _ _ _ _ _ _ q1288 q349 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1290 := Oom.fuse_both _ _ _ _ _ _ q1289 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                               have q1291 := Oom.fuse_left _ _ _ _ _ _ q296 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1292 := Oom.fuse_left _ _ _ _ _ _ q1291 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                               have q1294 := Oom.fuse_cancel _ _ _ _ _ _ q1293 q282 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1295 := Oom.fuse_both _ _ _ _ _ _ q1294 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                               have q1296 := Oom.fuse_left _ _ _ _ _ _ q253 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 q177 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q255
                               have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q1297 q239 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1299 := Oom.fuse_both _ _ _ _ _ _ q1298 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q1300 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001) (Int.ofNat 1)
                               have q1301 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000999999999999999999999999999999999999)
                               have q1302 := Oom.fuse_right _ _ _ _ _ _ q1300 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000999999999999999999999999999999999999) q1301
                               have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q81 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q1305 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000007)
                               have q1306 := Oom.fuse_cancel _ _ _ _ _ _ q1305 q22
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1307 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000006)
                               have q1308 := Oom.fuse_both _ _ _ _ _ _ q1306 Oom.dotU (Int.negSucc 6) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1307
                               have q1309 := Oom.fuse_pos _ _ _ _ _ _ q1308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q1310 := Oom.fuse_pos _ _ _ _ _ _ q1304 rfl rfl rfl true _ q1309 q698
                               have q1311 := Oom.fuse_both _ _ _ _ _ _ q189 q81 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) rfl
                               have q1312 := Oom.fuse_cancel _ _ _ _ _ _ q1311 q177 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1313 := Oom.fuse_both _ _ _ _ _ _ q1312 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q1314 := Oom.fuse_pos _ _ _ _ _ _ q1313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1310 q700
                               have q1315 := Oom.fuse_pos _ _ _ _ _ _ q1299 rfl rfl rfl true _ q1314 q702
                               have q1316 := Oom.fuse_pos _ _ _ _ _ _ q1295 rfl rfl rfl true _ q1315 q704
                               have q1317 := Oom.fuse_pos _ _ _ _ _ _ q1290 rfl rfl rfl true _ q1316 q706
                               have q1318 := Oom.fuse_cancel _ _ _ _ _ _ q1022 q1023 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1319 := Oom.fuse_both _ _ _ _ _ _ q1318 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q1320 := Oom.fuse_neg _ _ _ _ _ _ q1319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1317
                               have q1321 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1023 (Oom.dot (Int.ofNat 1) q1034 (Oom.dot (Int.ofNat 1) q502 Oom.dotZ))))) (Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1023 Oom.dotZ))) _ (And.left q1033) q1285 q1320
                               have q1322 := Oom.fuse_pos _ _ _ _ _ _ q1032 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1321)
                               have q1323 := Oom.fuse_neg _ _ _ _ _ _ q1026 rfl rfl rfl false false q1322
                               have q1324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (aim c)) (Oom.dot (Int.ofNat 1) q1023 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1018) q1323
                               let q1326 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (aim c + x)) q438)
                               have q1339 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.negSucc 29990) (Int.negSucc 29990) rfl
                               have q1340 := Oom.fuse_right _ _ _ _ _ _ q1339 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1341 := Oom.fuse_left _ _ _ _ _ _ q1340 (Oom.L (aim c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1342 := Oom.fuse_cancel _ _ _ _ _ _ q1341 (Oom.L (aim c + x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1343 := Oom.fuse_both _ _ _ _ _ _ q1342 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
                               have q1345 := Oom.fuse_cancel _ _ _ _ _ _ q1339 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 (Oom.L (aim c + x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
                               have q1350 := fun (q1325 : Oom.Miss true q439 → Oom.Miss true q85 → Oom.Miss true q440 → Oom.Miss true q415 → Oom.Miss true q86 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 3) Oom.dotU q996) → Oom.Miss true q1326 → False) (q1327 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (aim c + x)) (Oom.dot (Int.ofNat 1) (Oom.L
                                 (aim c)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (aim c + x)) (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))) → False) (q1328 : Oom.Miss true q439)
                                 (q1329 : Oom.Miss true q85) (q1330 : Oom.Miss true q440) (q1331 : Oom.Miss true q415) (q1332 : Oom.Miss true q86) (q1333 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q996)) (q1334 : Oom.Miss true q89) =>
                                 have q1336 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q996 rfl q1333 :); have q1337 := (fun (q1335 : Oom.Miss true q1326) => q1325 q1328 q1329 q1330 q1331 q1332 q1336 q1335 :); have q1349 := (fun
                                 (q1338 : Oom.Holds true q1326) => have q1344 := (Oom.fuse_pos _ _ _ _ _ _ q1343 rfl rfl rfl false _ q1333 q1338 :); have q1348 := (Oom.fuse_pos _ _ _ _ _ _ q1347 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q1334 q1338 :); (q1327 q1344 q1348 :) :); (Oom.pivot _ _ q1337 q1349 :)
                               let q1352 := Oom.L (aim c + (aim c + x))
                               let q1353 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1352 q438)
                               have q1365 := Oom.fuse_left _ _ _ _ _ _ q1340 (Oom.L (aim c + x)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q1352 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                               have q1371 := fun (q1351 : Oom.Miss true q1353 → Oom.Miss true q439 → Oom.Miss true q85 → Oom.Miss true q440 → Oom.Miss true q415 → Oom.Miss true q86 → False) (q1354 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1352 (Oom.dot (Int.ofNat 1) (Oom.L (aim c)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1352 (Oom.dot (Int.ofNat 1)
                                 (Oom.L (aim c + x)) Oom.dotZ))) → False) (q1355 : Oom.Miss true q439) (q1356 : Oom.Miss true q85) (q1357 : Oom.Miss true q440) (q1358 : Oom.Miss true q415) (q1359 : Oom.Miss true q86) (q1360 : Oom.Miss true
                                 (Oom.dot (Int.ofNat 3) Oom.dotU q996)) (q1361 : Oom.Miss true q1326) => have q1363 := (fun (q1362 : Oom.Miss true q1353) => q1351 q1362 q1355 q1356 q1357 q1358 q1359 :); have q1370 := (fun
                                 (q1364 : Oom.Holds true q1353) => have q1368 := (Oom.fuse_pos _ _ _ _ _ _ q1367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1361 q1364 :); (q1354 (@Oom.fuse_pos _ _ _ _ q1353 _
                                 (@Oom.fuse_both _ _ _ _ _ q996 (@Oom.fuse_cancel _ _ _ _ q438 q996 q1341 q1352 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) _ _ q1360 q1364) q1368 :) :); (Oom.pivot _ _ q1363 q1370 :)
                               let q1373 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Turn.goal c x)) (Oom.dot (Int.ofNat 1) q1352 Oom.dotZ))
                               let q1375 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Turn.goal c x)) q438)
                               have q1385 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.negSucc 29990) (Int.negSucc 29990) rfl
                               have q1386 := Oom.fuse_left _ _ _ _ _ _ q1385 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1387 := Oom.fuse_right _ _ _ _ _ _ q1386 q1352 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1388 := Oom.fuse_cancel _ _ _ _ _ _ q1387 (Oom.L (Turn.goal c x)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1389 := Oom.fuse_both _ _ _ _ _ _ q1388 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                               have q1392 := fun (q1372 : Oom.Miss false q1373 → False) (q1374 : Oom.Miss true q1375 → Oom.Miss true q439 → Oom.Miss true q85 → Oom.Miss true q440 → Oom.Miss true q415 → Oom.Miss true q86 → False)
                                 (q1376 : Oom.Miss true q1353) (q1377 : Oom.Miss true q439) (q1378 : Oom.Miss true q85) (q1379 : Oom.Miss true q440) (q1380 : Oom.Miss true q415) (q1381 : Oom.Miss true q86) => have q1383 := (fun
                                 (q1382 : Oom.Miss false q1373) => q1372 q1382 :); have q1391 := (fun (q1384 : Oom.Holds false q1373) => have q1390 := (Oom.fuse_pos _ _ _ _ _ _ q1389 rfl rfl rfl true _ q1376 q1384 :);
                                 (q1374 q1390 q1377 q1378 q1379 q1380 q1381 :) :); (Oom.pivot _ _ q1383 q1391 :)
                               have q1393 := Oom.eq_le (Turn.goal c x) _ (@Eq.refl ℕ (aim c + (aim c + x)))
                               let q1395 := Oom.L (low c.r)
                               let q1396 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1395 (Oom.dot (Int.ofNat 10000) q81 Oom.dotZ))
                               let q1398 := Oom.dot (Int.ofNat 1) q1395 q88
                               let q1399 := Oom.dot (Int.ofNat 3) Oom.dotU q1398
                               let q1400 := Oom.dot (Int.ofNat 1) q1395 q438
                               let q1401 := Oom.dot (Int.ofNat 2) Oom.dotU q1400
                               have q1411 := Oom.fuse_both _ _ _ _ _ _ q75 q81 (Int.negSucc 29990) (Int.ofNat 10000) (Int.negSucc 19990) rfl
                               have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1411 q1395 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                               have q1415 := Oom.fuse_left _ _ _ _ _ _ q1411 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1415 q1395 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q1419 := Oom.fuse_left _ _ _ _ _ _ q1411 q414 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q1395 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1423 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1424 := Oom.fuse_both _ _ _ _ _ _ q1423 q81 (Int.negSucc 29990) (Int.ofNat 10000) (Int.negSucc 19990) rfl
                               have q1425 := Oom.fuse_cancel _ _ _ _ _ _ q1424 q1395 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1426 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1429 := fun (q1394 : Oom.Miss false q1396 → False) (q1397 : Oom.Miss true q1375 → Oom.Miss true q439 → Oom.Miss true q1399 → Oom.Miss true q1401 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.ofNat 1) q1395 (Oom.dot (Int.ofNat 1) q414 q88))) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1395 (Oom.dot (Int.negSucc 29990) q81 (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)))) → False) (q1402 : Oom.Miss true q1375) (q1403 : Oom.Miss true q439) (q1404 : Oom.Miss true q85) (q1405 : Oom.Miss true q440) (q1406 : Oom.Miss true q415) (q1407 : Oom.Miss true q86) =>
                                 have q1409 := (fun (q1408 : Oom.Miss false q1396) => q1394 q1408 :); have q1428 := (fun (q1410 : Oom.Holds false q1396) => have q1414 := (Oom.fuse_pos _ _ _ _ _ _ q1413 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1404 q1410 :); have q1418 := (Oom.fuse_pos _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1405 q1410 :);
                                 have q1422 := (Oom.fuse_pos _ _ _ _ _ _ q1421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1406 q1410 :);
                                 have q1427 := (Oom.fuse_pos _ _ _ _ _ _ q1426 rfl rfl rfl true _ q1407 q1410 :); (q1397 q1402 q1403 q1414 q1418 q1422 q1427 :) :); (Oom.pivot _ _ q1409 q1428 :)
                               have q1430 := Oom.eq_le (low c.r) _ (@Eq.refl ℕ (c.r ^ shield 10000 :))
                               have q1431 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                               let q1432 := Oom.L (c.r ^ shield 10000)
                               have q1433 := Oom.fuse_left _ _ _ _ _ _ q1431 q1432 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1434 := Oom.fuse_cancel _ _ _ _ _ _ q1433 q1395 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1435 := Oom.fuse_both _ _ _ _ _ _ q1434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1436 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                               have q1437 := Oom.fuse_right _ _ _ _ _ _ q638 q81 (Int.ofNat 10000) (Int.negSucc 0) rfl
                               have q1438 := Oom.fuse_left _ _ _ _ _ _ q1437 q913 (Int.ofNat 10000) (Int.ofNat 1) rfl
                               have q1439 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q1432 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1440 := Oom.fuse_both _ _ _ _ _ _ q1439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1441 := Oom.fuse_neg _ _ _ _ _ _ q1440 rfl rfl rfl false false q932
                               have q1442 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000001)
                               have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1442 q22 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1444 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000)
                               have q1445 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1444
                               have q1446 := Oom.fuse_pos _ _ _ _ _ _ q1445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q1447 := Oom.fuse_right _ _ _ _ _ _ q717 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                               have q1448 := Oom.fuse_cancel _ _ _ _ _ _ q1447 q81 (Int.negSucc 9999) (Int.ofNat 1) rfl
                               have q1449 := Oom.fuse_both _ _ _ _ _ _ q1448 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1450 := Oom.fuse_pos _ _ _ _ _ _ q1449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1446 q698
                               have q1451 := Oom.fuse_cancel _ _ _ _ _ _ q1431 q1432 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1452 := Oom.fuse_both _ _ _ _ _ _ q1451 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1453 := Oom.fuse_neg _ _ _ _ _ _ q1452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1450
                               have q1454 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1432 (Oom.dot (Int.ofNat 10000) q913 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q1432 Oom.dotZ))) _ q1436 q1441 q1453
                               have q1455 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                               have q1456 := Oom.fuse_cancel _ _ _ _ _ _ q1455 q1432 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1457 := Oom.fuse_both _ _ _ _ _ _ q1456 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1458 := Oom.fuse_pos _ _ _ _ _ _ q1457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1454)
                               have q1459 := Oom.fuse_neg _ _ _ _ _ _ q1435 rfl rfl rfl false false q1458
                               have q1460 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1395 (Oom.dot (Int.ofNat 1) q1432 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1430) q1459
                               let q1462 := Oom.L (rates m.shape.market + 1)
                               let q1463 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1462 q1398)
                               have q1474 := Oom.fuse_left _ _ _ _ _ _ q1339 q414 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1475 := Oom.fuse_right _ _ _ _ _ _ q1474 q1395 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q1462 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1479 := Oom.fuse_right _ _ _ _ _ _ q1423 q81 (Int.negSucc 29990) (Int.negSucc 29990) rfl
                               have q1480 := Oom.fuse_right _ _ _ _ _ _ q1479 q1395 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1481 := Oom.fuse_cancel _ _ _ _ _ _ q1480 q1462 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1482 := Oom.fuse_both _ _ _ _ _ _ q1481 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1485 := fun (q1461 : Oom.Miss true q1375 → Oom.Miss true q439 → Oom.Miss true q1399 → Oom.Miss true q1463 → Oom.Miss true q1401 → False) (q1464 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1462 (Oom.dot (Int.ofNat 1) q414 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1462 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
                                 (q1465 : Oom.Miss true q1375) (q1466 : Oom.Miss true q439) (q1467 : Oom.Miss true q1399) (q1468 : Oom.Miss true q1401) (q1469 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1395
                                 (Oom.dot (Int.ofNat 1) q414 q88)))) (q1470 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1395 (Oom.dot (Int.negSucc 29990) q81 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) =>
                                 have q1472 := (fun (q1471 : Oom.Miss true q1463) => q1461 q1465 q1466 q1467 q1471 q1468 :); have q1484 := (fun (q1473 : Oom.Holds true q1463) =>
                                 have q1478 := (Oom.fuse_pos _ _ _ _ _ _ q1477 rfl rfl rfl false _ q1469 q1473 :); have q1483 := (Oom.fuse_pos _ _ _ _ _ _ q1482 rfl rfl rfl false _ q1470 q1473 :); (q1464 q1478 q1483 :) :);
                                 (Oom.pivot _ _ q1472 q1484 :)
                               let q1487 := Oom.L (2 * x)
                               let q1488 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1487 (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))
                               have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1385 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1499 := Oom.fuse_left _ _ _ _ _ _ q1498 q1395 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1500 := Oom.fuse_left _ _ _ _ _ _ q1499 q1462 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1501 := Oom.fuse_cancel _ _ _ _ _ _ q1500 q1487 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1502 := Oom.fuse_both _ _ _ _ _ _ q1501 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) rfl
                               have q1505 := fun (q1486 : Oom.Miss false q1488 → False) (q1489 : Oom.Miss true q1375 → Oom.Miss true q439 → Oom.Miss true q1399 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1487
                                 (Oom.dot (Int.ofNat 1) q1462 q1400))) → Oom.Miss true q1401 → False) (q1490 : Oom.Miss true q1375) (q1491 : Oom.Miss true q439) (q1492 : Oom.Miss true q1399) (q1493 : Oom.Miss true q1463)
                                 (q1494 : Oom.Miss true q1401) => have q1496 := (fun (q1495 : Oom.Miss false q1488) => q1486 q1495 :); have q1504 := (fun (q1497 : Oom.Holds false q1488) =>
                                 have q1503 := (Oom.fuse_pos _ _ _ _ _ _ q1502 rfl rfl rfl true _ q1493 q1497 :); (q1489 q1490 q1491 q1492 q1503 q1494 :) :); (Oom.pivot _ _ q1496 q1504 :)
                               have q1506 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * x)))
                               have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L x) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1508 := Oom.fuse_left _ _ _ _ _ _ q1507 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q1508 q1487 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1510 := Oom.fuse_both _ _ _ _ _ _ q1509 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1511 := Oom.fuse_neg _ _ _ _ _ _ q1510 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q75 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                 (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true))))
                               have q1512 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.ofNat 4000) (Int.ofNat 4000) rfl
                               have q1513 := Oom.fuse_right _ _ _ _ _ _ q1512 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1514 := Oom.fuse_right _ _ _ _ _ _ q1513 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1515 := Oom.fuse_right _ _ _ _ _ _ q1514 q282 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1516 := Oom.fuse_right _ _ _ _ _ _ q1515 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1517 := Oom.fuse_cancel _ _ _ _ _ _ q1516 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1518 := Oom.fuse_both _ _ _ _ _ _ q1517 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                               have q1519 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.ofNat 4000) (Int.ofNat 4000) rfl
                               have q1520 := Oom.fuse_left _ _ _ _ _ _ q1519 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1521 := Oom.fuse_left _ _ _ _ _ _ q1520 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 q282 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                               have q1523 := Oom.fuse_cancel _ _ _ _ _ _ q1522 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1524 := Oom.fuse_both _ _ _ _ _ _ q1523 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                               have q1525 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
                               have q1526 := Oom.fuse_left _ _ _ _ _ _ q1525 q81 (Int.ofNat 4000) (Int.ofNat 2000) rfl
                               have q1527 := Oom.fuse_left _ _ _ _ _ _ q1526 q177 (Int.ofNat 4) (Int.ofNat 2) rfl
                               have q1528 := Oom.fuse_both _ _ _ _ _ _ q1527 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999) rfl
                               have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1528 q282 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                               have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1531 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000005000) (Int.ofNat 1)
                               have q1532 := Oom.fuse_left _ _ _ _ _ _ q1531 q81 (Int.ofNat 2000) (Int.ofNat 2000) (@Eq.refl ℤ (Int.ofNat 2000))
                               have q1533 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997)
                               have q1534 := Oom.fuse_both _ _ _ _ _ _ q1532 q177 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) q1533
                               have q1535 := Oom.fuse_cancel _ _ _ _ _ _ q1534 q239 (Int.negSucc 500000000000000000500000000000000000000000000000004999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1536 := Oom.fuse_both _ _ _ _ _ _ q1535 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1537 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998) (Int.ofNat 1)
                               have q1538 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999)
                               have q1539 := Oom.fuse_both _ _ _ _ _ _ q1537 q81 (Int.ofNat 2000) (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999) q1538
                               have q1540 := Oom.fuse_cancel _ _ _ _ _ _ q1539 q177 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1541 := Oom.fuse_both _ _ _ _ _ _ q1540 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1542 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000) (Int.ofNat 1)
                               have q1543 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999999999999999999999999999999999999999)
                               have q1544 := Oom.fuse_right _ _ _ _ _ _ q1542 q22 (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999999999999999999999999999999999999999) q1543
                               have q1545 := Oom.fuse_cancel _ _ _ _ _ _ q1544 q81 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ
                                 (Int.ofNat 0))
                               have q1546 := Oom.fuse_both _ _ _ _ _ _ q1545 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1547 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000000000000000000000000000000000000000)
                                 (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000000000000000000000000000000000000000000000000000000001)
                               have q1548 := Oom.fuse_cancel _ _ _ _ _ _ q1547 q22
                                 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999997999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1549 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999998000000000000000000000000000000000000000000000000000000000)
                               have q1550 := Oom.fuse_both _ _ _ _ _ _ q1548 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1549
                               have q1551 := Oom.fuse_pos _ _ _ _ _ _ q1550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q1552 := Oom.fuse_pos _ _ _ _ _ _ q1546 rfl rfl rfl true _ q1551 q698
                               have q1553 := Oom.fuse_pos _ _ _ _ _ _ q1541 rfl rfl rfl true _ q1552 q700
                               have q1554 := Oom.fuse_pos _ _ _ _ _ _ q1536 rfl rfl rfl true _ q1553 q702
                               have q1555 := Oom.fuse_pos _ _ _ _ _ _ q1530 rfl rfl rfl true _ q1554 q704
                               have q1556 := Oom.fuse_pos _ _ _ _ _ _ q1524 rfl rfl rfl true _ q1555 q706
                               have q1557 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q480 q992)
                               have q1558 := Oom.fuse_pos _ _ _ _ _ _ q1518 rfl rfl rfl true _ q1556 q1557
                               have q1559 := Oom.fuse_right _ _ _ _ _ _ q69 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1560 := Oom.fuse_cancel _ _ _ _ _ _ q1559 q1487 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1561 := Oom.fuse_both _ _ _ _ _ _ q1560 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                               have q1562 := Oom.fuse_neg _ _ _ _ _ _ q1561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1558
                               have q1563 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1487 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))))) (Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1487 Oom.dotZ))) _ q1506 q1511 q1562
                               let q1565 := Oom.L q5
                               let q1566 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1565 q1400)
                               have q1576 := Oom.fuse_right _ _ _ _ _ _ q1340 q1395 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1577 := Oom.fuse_left _ _ _ _ _ _ q1576 q1462 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1578 := Oom.fuse_left _ _ _ _ _ _ q1577 q1487 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1579 := Oom.fuse_cancel _ _ _ _ _ _ q1578 q1565 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1580 := Oom.fuse_both _ _ _ _ _ _ q1579 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) rfl
                               have q1584 := fun (q1564 : Oom.Miss true q1375 → Oom.Miss true q439 → Oom.Miss true q1399 → Oom.Miss true q1566 → False) (q1567 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565
                                 (Oom.dot (Int.ofNat 1) q1487 (Oom.dot (Int.ofNat 1) q1462 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565 Oom.dotZ)) → False) (q1568 : Oom.Miss true q1375)
                                 (q1569 : Oom.Miss true q439) (q1570 : Oom.Miss true q1399) (q1571 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1487 (Oom.dot (Int.ofNat 1) q1462 q1400))))
                                 (q1572 : Oom.Miss true q1401) => have q1574 := (fun (q1573 : Oom.Miss true q1566) => q1564 q1568 q1569 q1570 q1573 :); have q1583 := (fun (q1575 : Oom.Holds true q1566) =>
                                 have q1581 := (Oom.fuse_pos _ _ _ _ _ _ q1580 rfl rfl rfl false _ q1571 q1575 :); (q1567 q1581 (@Oom.fuse_pos _ _ _ _ q1566 q1401 (@Oom.fuse_both _ _ _ _ _ q1400
                                 (@Oom.fuse_cancel _ _ _ _ q1400 q1400 q1576 q1565 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1572 q1575) :) :);
                                 (Oom.pivot _ _ q1574 q1583 :)
                               let q1586 := Oom.L q6
                               let q1587 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1586 q1400)
                               have q1596 := Oom.fuse_right _ _ _ _ _ _ q1345 q1395 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1597 := Oom.fuse_cancel _ _ _ _ _ _ q1596 q1586 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1598 := Oom.fuse_both _ _ _ _ _ _ q1597 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                               have q1600 := Oom.fuse_left _ _ _ _ _ _ q1576 q1565 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1601 := Oom.fuse_cancel _ _ _ _ _ _ q1600 q1586 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1602 := Oom.fuse_both _ _ _ _ _ _ q1601 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                               have q1605 := fun (q1585 : Oom.Miss true q1375 → Oom.Miss true q1587 → Oom.Miss true q439 → False) (q1588 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1586 (Oom.dot (Int.ofNat 1)
                                 (Oom.L x) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1586 (Oom.dot (Int.ofNat 1) q1565 Oom.dotZ))) → False) (q1589 : Oom.Miss true q1375)
                                 (q1590 : Oom.Miss true q439) (q1591 : Oom.Miss true q1399) (q1592 : Oom.Miss true q1566) => have q1594 := (fun (q1593 : Oom.Miss true q1587) => q1585 q1589 q1593 q1590 :); have q1604 := (fun
                                 (q1595 : Oom.Holds true q1587) => have q1599 := (Oom.fuse_pos _ _ _ _ _ _ q1598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1591 q1595 :);
                                 have q1603 := (Oom.fuse_pos _ _ _ _ _ _ q1602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1592 q1595 :); (q1588 q1599 q1603 :) :); (Oom.pivot _ _ q1594 q1604 :)
                               let q1607 := Oom.L q7
                               let q1608 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1607 q438)
                               have q1616 := Oom.fuse_left _ _ _ _ _ _ q1340 q1395 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1617 := Oom.fuse_left _ _ _ _ _ _ q1616 q1586 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1618 := Oom.fuse_cancel _ _ _ _ _ _ q1617 q1607 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1619 := Oom.fuse_both _ _ _ _ _ _ q1618 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q1623 := fun (q1606 : Oom.Miss true q1375 → Oom.Miss true q1608 → False) (q1609 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1607 (Oom.dot (Int.ofNat 1) q1586 (Oom.dot
                                 (Int.ofNat 1) q1395 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1607 Oom.dotZ)) → False) (q1610 : Oom.Miss true q1375) (q1611 : Oom.Miss true q1587)
                                 (q1612 : Oom.Miss true q439) => have q1614 := (fun (q1613 : Oom.Miss true q1608) => q1606 q1610 q1613 :); have q1622 := (fun (q1615 : Oom.Holds true q1608) =>
                                 have q1620 := (Oom.fuse_pos _ _ _ _ _ _ q1619 rfl rfl rfl false _ q1611 q1615 :); (q1609 q1620 (@Oom.fuse_pos _ _ _ _ q1608 q439 (@Oom.fuse_both _ _ _ _ _ q438
                                 (@Oom.fuse_cancel _ _ _ _ q438 q438 q1340 q1607 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1612 q1615) :) :);
                                 (Oom.pivot _ _ q1614 q1622 :)
                               let q1625 := Oom.L q8
                               let q1626 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1625 q438)
                               have q1632 := Oom.fuse_left _ _ _ _ _ _ q1340 (Oom.L (Turn.goal c x)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1633 := Oom.fuse_cancel _ _ _ _ _ _ q1632 q1625 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1634 := Oom.fuse_both _ _ _ _ _ _ q1633 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q1636 := Oom.fuse_left _ _ _ _ _ _ q1340 q1607 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1637 := Oom.fuse_cancel _ _ _ _ _ _ q1636 q1625 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1638 := Oom.fuse_both _ _ _ _ _ _ q1637 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q1642 := fun (q1624 : Oom.Miss true q1626 → False) (q1627 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1625 (Oom.dot (Int.ofNat 1) (Oom.L
                                 (Turn.goal c x)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1625 (Oom.dot (Int.ofNat 1) q1607 Oom.dotZ))) → False) (q1628 : Oom.Miss true q1375)
                                 (q1629 : Oom.Miss true q1608) => have q1640 := (fun (q1631 : Oom.Holds true q1626) => have q1635 := (Oom.fuse_pos _ _ _ _ _ _ q1634 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q1628 q1631 :); have q1639 := (Oom.fuse_pos _ _ _ _ _ _ q1638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1629 q1631 :); (q1627 q1635 q1639 :) :);
                                 (Oom.pivot _ _ (fun (q1630 : Oom.Miss true q1626) => q1624 q1630) q1640 :)
                               let q1644 := Oom.L q4
                               have q1647 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 29990) (Int.ofNat 29991) rfl
                               have q1648 := Oom.fuse_right _ _ _ _ _ _ q1647 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1649 := Oom.fuse_left _ _ _ _ _ _ q1648 q1644 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1649 q1625 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1652 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 29991) (Int.negSucc 29990) rfl
                               have q1653 := Oom.fuse_cancel _ _ _ _ _ _ q1652 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1654 := Oom.fuse_cancel _ _ _ _ _ _ q1653 q1644 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1655 := Oom.fuse_both _ _ _ _ _ _ q1654 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q1657 := Oom.L (q3 + 1)
                               have q1661 := fun (q1656 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1644 (Oom.dot (Int.negSucc 0) q1657 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))))) (q1658 : Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) (q1659 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1657 Oom.dotZ))) =>
                                 Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1644 _ _ _ (@Oom.Order.step _ _ _ q1657 _ _ rfl) rfl) q1656) q1658 q1659
                               have q1662 := Oom.fuse_left _ _ _ _ _ _ q1648 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1663 := Oom.fuse_left _ _ _ _ _ _ q1662 q1657 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1664 := Oom.fuse_cancel _ _ _ _ _ _ q1663 q1644 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1665 := Oom.fuse_both _ _ _ _ _ _ q1664 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1666 := Oom.fuse_both _ _ _ _ _ _ q75 q81 (Int.ofNat 29991) (Int.ofNat 9) (Int.ofNat 30000) rfl
                               have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q1666 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1668 := Oom.fuse_left _ _ _ _ _ _ q1667 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q1657 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                               let q1672 := Oom.L (c.r ^ shield 30000)
                               have q1673 := Oom.eq_le _ q2 (@Eq.refl ℕ (c.r ^ shield 30000 :))
                               have q1675 := fun (q1671 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) q1672 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1673 (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q1672 _ _ _ rfl) q1671)
                               have q1676 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 29999) (Int.ofNat 30000) rfl
                               have q1677 := Oom.fuse_left _ _ _ _ _ _ q1676 q1672 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1678 := Oom.fuse_cancel _ _ _ _ _ _ q1677 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1679 := Oom.fuse_both _ _ _ _ _ _ q1678 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1680 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 30000 :)) _ (shield_eq 30000) (@Eq.refl Bool true)
                               have q1681 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 30000)
                               have q1682 := Oom.fuse_right _ _ _ _ _ _ q1681 q81 (Int.negSucc 29999) (Int.ofNat 1) rfl
                               have q1683 := Oom.fuse_left _ _ _ _ _ _ q1682 q913 (Int.negSucc 29999) (Int.negSucc 0) rfl
                               have q1684 := Oom.fuse_cancel _ _ _ _ _ _ q1683 q1672 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1685 := Oom.fuse_both _ _ _ _ _ _ q1684 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1686 := Oom.fuse_neg _ _ _ _ _ _ q1685 rfl rfl rfl false false q972
                               have q1687 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1672 (Oom.dot (Int.negSucc 29999) q913 Oom.dotZ)))) _ q1680 q1686
                               have q1688 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 30000) (Int.negSucc 29999) rfl
                               have q1689 := Oom.fuse_cancel _ _ _ _ _ _ q1688 q1672 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1690 := Oom.fuse_both _ _ _ _ _ _ q1689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1691 := Oom.fuse_pos _ _ _ _ _ _ q1690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1687)
                               have q1692 := Oom.fuse_neg _ _ _ _ _ _ q1679 rfl rfl rfl false false q1691
                               have q1693 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1675 q1692)
                               have q1694 := Oom.fuse_cancel _ _ _ _ _ _ q1688 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1695 := Oom.fuse_both _ _ _ _ _ _ q1694 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1696 := Oom.fuse_pos _ _ _ _ _ _ q1695 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1693
                               have q1697 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (q3 + 1)))
                               have q1698 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.ofNat 9) (Int.negSucc 8) rfl
                               have q1699 := Oom.fuse_right _ _ _ _ _ _ q1698 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1700 := Oom.fuse_left _ _ _ _ _ _ q1699 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1701 := Oom.fuse_cancel _ _ _ _ _ _ q1700 q1657 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1702 := Oom.fuse_both _ _ _ _ _ _ q1701 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1703 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.negSucc 8) (Int.ofNat 9) rfl
                               have q1704 := Oom.fuse_cancel _ _ _ _ _ _ q1703 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1705 := Oom.fuse_cancel _ _ _ _ _ _ q1704 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1706 := Oom.fuse_both _ _ _ _ _ _ q1705 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q1708 := Oom.L (x / c.r ^ 9)
                               have q1710 := fun (q1707 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot (Int.negSucc 0) q1708 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q3 (@Eq.refl ℕ
                                 (x / c.r ^ 9 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1708 _ _ _ rfl) q1707)
                               let q1712 := Oom.L (c.r ^ 9)
                               let q1714 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1712 Oom.dotZ)
                               have q1715 := Oom.Laws.L_div_lo _ _ _ (@Eq.refl ℕ (x / c.r ^ 9 :))
                               have q1717 := fun (q1711 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1708 (Oom.dot (Int.ofNat 1) q1712 (Oom.dot (Int.negSucc 0) (Oom.L x) Oom.dotZ)))))
                                 (q1713 : Oom.Miss false q1714) => And.left q1715 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1708 _ _ _ (@Oom.Order.step _ _ _ q1712 _ _ rfl) rfl) q1711) q1713
                               have q1718 := Oom.fuse_cancel _ _ _ _ _ _ q1698 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1719 := Oom.fuse_left _ _ _ _ _ _ q1718 q1712 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1720 := Oom.fuse_cancel _ _ _ _ _ _ q1719 q1708 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1721 := Oom.fuse_both _ _ _ _ _ _ q1720 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1722 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                               have q1723 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
                               have q1724 := Oom.fuse_right _ _ _ _ _ _ q1723 q81 (Int.ofNat 9) (Int.negSucc 0) rfl
                               have q1725 := Oom.fuse_left _ _ _ _ _ _ q1724 q913 (Int.ofNat 9) (Int.ofNat 1) rfl
                               have q1726 := Oom.fuse_cancel _ _ _ _ _ _ q1725 q1712 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1727 := Oom.fuse_both _ _ _ _ _ _ q1726 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1728 := Oom.fuse_neg _ _ _ _ _ _ q1727 rfl rfl rfl false false q932
                               have q1729 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 1)
                               have q1730 := Oom.fuse_right _ _ _ _ _ _ q1729 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 8999999999999999999999999999999999999) rfl
                               have q1731 := Oom.fuse_cancel _ _ _ _ _ _ q1730 q81 (Int.negSucc 8) (Int.ofNat 1) rfl
                               have q1732 := Oom.fuse_both _ _ _ _ _ _ q1731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1733 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9000000000000000000000000000000000000) (Int.ofNat 9000000000000000000000000000000000000000000000000000001)
                               have q1734 := Oom.fuse_cancel _ _ _ _ _ _ q1733 q22 (Int.negSucc 8999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1735 := @Eq.refl ℤ (Int.negSucc 9000000000000000000000000000000000000000000000000000000)
                               have q1736 := Oom.fuse_both _ _ _ _ _ _ q1734 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1735
                               have q1737 := Oom.fuse_pos _ _ _ _ _ _ q1736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q692
                               have q1738 := Oom.fuse_pos _ _ _ _ _ _ q1732 rfl rfl rfl true _ q1737 q698
                               have q1739 := Oom.fuse_cancel _ _ _ _ _ _ q1698 q1712 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1740 := Oom.fuse_both _ _ _ _ _ _ q1739 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1741 := Oom.fuse_neg _ _ _ _ _ _ q1740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1738
                               have q1742 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1712 (Oom.dot (Int.ofNat 9) q913 Oom.dotZ)))) (Oom.Miss false q1714) _ q1722 q1728 q1741
                               have q1743 := Oom.fuse_cancel _ _ _ _ _ _ q1703 q1712 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1744 := Oom.fuse_both _ _ _ _ _ _ q1743 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1745 := Oom.fuse_pos _ _ _ _ _ _ q1744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1742)
                               have q1746 := Oom.fuse_neg _ _ _ _ _ _ q1721 rfl rfl rfl false false q1745
                               have q1747 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ 9 :)) _ (@Eq.refl ℕ 9) (@Eq.refl Bool true)
                               have q1748 := Oom.fuse_right _ _ _ _ _ _ q1723 q81 (Int.negSucc 8) (Int.ofNat 1) rfl
                               have q1749 := Oom.fuse_left _ _ _ _ _ _ q1748 q913 (Int.negSucc 8) (Int.negSucc 0) rfl
                               have q1750 := Oom.fuse_cancel _ _ _ _ _ _ q1749 q1712 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1751 := Oom.fuse_both _ _ _ _ _ _ q1750 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1752 := Oom.fuse_neg _ _ _ _ _ _ q1751 rfl rfl rfl false false q972
                               have q1753 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1712 (Oom.dot (Int.negSucc 8) q913 Oom.dotZ)))) _ q1747 q1752
                               have q1754 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.negSucc 8) (Int.negSucc 8) rfl
                               have q1755 := Oom.fuse_cancel _ _ _ _ _ _ q1754 q1712 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1756 := Oom.fuse_both _ _ _ _ _ _ q1755 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1757 := Oom.fuse_pos _ _ _ _ _ _ q1736 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q1758 := Oom.fuse_pos _ _ _ _ _ _ q1732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1757 q698
                               have q1759 := Oom.fuse_pos _ _ _ _ _ _ q1756 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1758 (Oom.FM.Forward.toHolds _ _ q1753)
                               have q1760 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1708 (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.ofNat 9) q81 Oom.dotZ))))) _ q1759
                               have q1761 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1717 q1746 q1760)
                               have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1704 q1708 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1764 := Oom.fuse_pos _ _ _ _ _ _ q1763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1761
                               have q1765 := Oom.fuse_left _ _ _ _ _ _ q1699 q1708 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1765 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1768 := Oom.fuse_neg _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1764
                               have q1769 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1710 q1768)
                               have q1770 := Oom.fuse_pos _ _ _ _ _ _ q1706 rfl rfl rfl true _ Oom.miss_zero q1769
                               have q1771 := Oom.fuse_neg _ _ _ _ _ _ q1702 rfl rfl rfl false false q1770
                               have q1772 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1657 (Oom.dot (Int.negSucc 0) (Oom.L q3) Oom.dotZ)))) _ q1697 q1771
                               have q1773 := Oom.fuse_pos _ _ _ _ _ _ q1670 rfl rfl rfl true _ q1696 (Oom.FM.Forward.toHolds _ _ q1772)
                               have q1774 := Oom.fuse_neg _ _ _ _ _ _ q1665 rfl rfl rfl false false q1773
                               have q1775 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 30000) (Int.ofNat 1)
                               have q1776 := Oom.fuse_right _ _ _ _ _ _ q1775 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 29999999999999999999999999999999999999999) rfl
                               have q1777 := Oom.fuse_cancel _ _ _ _ _ _ q1776 q81 (Int.negSucc 29999) (Int.ofNat 1) rfl
                               have q1778 := Oom.fuse_both _ _ _ _ _ _ q1777 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1779 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 30000000000000000000000000000000000000000) (Int.ofNat 30000000000000000000000000000000000000000000000000000000001)
                               have q1780 := Oom.fuse_cancel _ _ _ _ _ _ q1779 q22 (Int.negSucc 29999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1781 := @Eq.refl ℤ (Int.negSucc 30000000000000000000000000000000000000000000000000000000000)
                               have q1782 := Oom.fuse_both _ _ _ _ _ _ q1780 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1781
                               have q1783 := Oom.fuse_pos _ _ _ _ _ _ q1782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q1784 := Oom.fuse_pos _ _ _ _ _ _ q1778 rfl rfl rfl false _ q1783 q698
                               have q1785 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.negSucc 29999) (Int.negSucc 29999) rfl
                               have q1786 := Oom.fuse_cancel _ _ _ _ _ _ q1785 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1787 := Oom.fuse_both _ _ _ _ _ _ q1786 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1788 := Oom.fuse_pos _ _ _ _ _ _ q1787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1784 q1693
                               let q1789 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1644 q438)
                               have q1790 := Oom.FM.Forward.constImp (Oom.Miss false q1789) _ q1788
                               have q1791 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.ofNat 9) (Int.ofNat 9) rfl
                               have q1792 := Oom.fuse_right _ _ _ _ _ _ q1791 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1793 := Oom.fuse_cancel _ _ _ _ _ _ q1792 q1657 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1794 := Oom.fuse_both _ _ _ _ _ _ q1793 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1795 := Oom.fuse_both _ _ _ _ _ _ q75 q81 (Int.ofNat 9) (Int.ofNat 4000) (Int.ofNat 4009) rfl
                               have q1796 := Oom.fuse_right _ _ _ _ _ _ q1795 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1797 := Oom.fuse_right _ _ _ _ _ _ q1796 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1798 := Oom.fuse_right _ _ _ _ _ _ q1797 q282 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1799 := Oom.fuse_right _ _ _ _ _ _ q1798 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1800 := Oom.fuse_cancel _ _ _ _ _ _ q1799 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1801 := Oom.fuse_both _ _ _ _ _ _ q1800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1802 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                               have q1803 := Oom.fuse_left _ _ _ _ _ _ q1802 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1804 := Oom.fuse_left _ _ _ _ _ _ q1803 q239 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                               have q1805 := Oom.fuse_both _ _ _ _ _ _ q1804 q282 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                               have q1806 := Oom.fuse_cancel _ _ _ _ _ _ q1805 q349 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1807 := Oom.fuse_both _ _ _ _ _ _ q1806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1808 := Oom.fuse_left _ _ _ _ _ _ q296 q81 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                               have q1809 := Oom.fuse_left _ _ _ _ _ _ q1808 q177 (Int.ofNat 4) (Int.ofNat 4) rfl
                               have q1810 := Oom.fuse_both _ _ _ _ _ _ q1809 q239 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                               have q1811 := Oom.fuse_cancel _ _ _ _ _ _ q1810 q282 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1812 := Oom.fuse_both _ _ _ _ _ _ q1811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1813 := Oom.fuse_left _ _ _ _ _ _ q253 q81 (Int.ofNat 4009) (Int.ofNat 4009) rfl
                               have q1814 := Oom.fuse_both _ _ _ _ _ _ q1813 q177 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q255
                               have q1815 := Oom.fuse_cancel _ _ _ _ _ _ q1814 q239 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1816 := Oom.fuse_both _ _ _ _ _ _ q1815 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1817 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                                 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995991)
                               have q1818 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999995990)
                               have q1819 := Oom.fuse_both _ _ _ _ _ _ q1817 q81 (Int.ofNat 4009) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q1818
                               have q1820 := Oom.fuse_cancel _ _ _ _ _ _ q1819 q177 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1821 := Oom.fuse_both _ _ _ _ _ _ q1820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1822 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                               have q1823 := Oom.fuse_right _ _ _ _ _ _ q1822 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                               have q1824 := Oom.fuse_cancel _ _ _ _ _ _ q1823 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1825 := Oom.fuse_both _ _ _ _ _ _ q1824 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1826 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                               have q1827 := Oom.fuse_cancel _ _ _ _ _ _ q1826 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1828 := Oom.fuse_both _ _ _ _ _ _ q1827 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q1829 := Oom.fuse_pos _ _ _ _ _ _ q1828 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q692
                               have q1830 := Oom.fuse_pos _ _ _ _ _ _ q1825 rfl rfl rfl false _ q1829 q698
                               have q1831 := Oom.fuse_pos _ _ _ _ _ _ q1821 rfl rfl rfl false _ q1830 q700
                               have q1832 := Oom.fuse_pos _ _ _ _ _ _ q1816 rfl rfl rfl false _ q1831 q702
                               have q1833 := Oom.fuse_pos _ _ _ _ _ _ q1812 rfl rfl rfl false _ q1832 q704
                               have q1834 := Oom.fuse_pos _ _ _ _ _ _ q1807 rfl rfl rfl false _ q1833 q706
                               have q1835 := Oom.fuse_pos _ _ _ _ _ _ q1801 rfl rfl rfl false _ q1834 q1557
                               have q1836 := Oom.fuse_pos _ _ _ _ _ _ q1794 rfl rfl rfl false _ q1835 (Oom.FM.Forward.toHolds _ _ q1772)
                               have q1837 := Oom.FM.Forward.constImp (Oom.Miss false q1789) _ q1836
                               have q1838 := Oom.FM.Forward.lift3 _ _ _ _ q1661 q1774 q1790 q1837
                               have q1839 := Oom.fuse_pos _ _ _ _ _ _ q1655 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1838)
                               have q1840 := Oom.fuse_neg _ _ _ _ _ _ q1651 rfl rfl rfl true true q1839
                               have q1841 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                               have q1846 := fun (q1843 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1607 (Oom.dot (Int.ofNat 1) q1586 (Oom.dot (Int.ofNat 1) q1395 Oom.dotZ))))) (q1844 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1607 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1607 _ _ _
                                 (@Oom.Order.step _ _ q1395 q1586 _ _ rfl) rfl) q1843) q1844
                               have q1847 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
                               have q1852 := fun (q1849 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565 (Oom.dot (Int.ofNat 1) q1487 (Oom.dot (Int.ofNat 1) q1462 Oom.dotZ))))) (q1850 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1565 _ _ _
                                 (@Oom.Order.step _ _ q1462 q1487 _ _ rfl) rfl) q1849) q1850
                               have q1854 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (rates m.shape.market + 1))
                               have q1857 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (aim c + (aim c + x)))
                               have q1858 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (aim c + x)))
                               let q1862 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L τ) (Oom.dot (Int.negSucc 0) q414 Oom.dotZ))
                               have q1868 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1869 := Oom.fuse_right _ _ _ _ _ _ q1868 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1870 := Oom.fuse_cancel _ _ _ _ _ _ q1869 (Oom.L τ) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1871 := Oom.fuse_both _ _ _ _ _ _ q1870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1874 := fun (q1861 : Oom.Miss false q1862 → False) (q1863 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L τ) (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ))) → False)
                                 (q1864 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) => have q1866 := (fun (q1865 : Oom.Miss false q1862) => q1861 q1865 :);
                                 have q1873 := (fun (q1867 : Oom.Holds false q1862) => have q1872 := (Oom.fuse_pos _ _ _ _ _ _ q1871 rfl rfl rfl false _ q1864 q1867 :); (q1863 q1872 :) :); (Oom.pivot _ _ q1866 q1873 :)
                               have q1877 := fun (q1875 : Oom.Miss false q1862) => Oom.Laws.L_leRow _ _ hN (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q414 _ _ _ rfl) q1875)
                               have q1878 := Oom.combine _ _ _ q1874 q1877 (Oom.Laws.L_leRow _ _ small)
                               have q1879 := Oom.fuse_right _ _ _ _ _ _ q69 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1880 := Oom.fuse_left _ _ _ _ _ _ q1879 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1881 := Oom.fuse_cancel _ _ _ _ _ _ q1880 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1882 := Oom.fuse_both _ _ _ _ _ _ q1881 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1883 := Oom.fuse_cancel _ _ _ _ _ _ q75 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1884 := Oom.fuse_cancel _ _ _ _ _ _ q1883 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1885 := Oom.fuse_both _ _ _ _ _ _ q1884 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q1886 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                               have q1887 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)) :) q1886
                               have q1888 := Oom.fuse_pos _ _ _ _ _ _ q1885 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1887
                               have q1889 := Oom.fuse_neg _ _ _ _ _ _ q1882 rfl rfl rfl false false q1888
                               have q1890 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _
                                 (Scale.M_upper c)) q1889
                               have q1898 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                               have q1899 := fun (q1 : Nat.lt q4 q8) => have q1646 := (fun (q1643 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1625 (Oom.dot (Int.negSucc 0) q1644 Oom.dotZ)))) => And.left
                                 (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1644 q1625 _ _ rfl) q1643) :); have q1842 := (Oom.combine _ _ _ q1642 (Oom.FM.Forward.lift1 _ _ q1646 q1840) q1841 :);
                                 have q1848 := (Oom.combine _ _ _ q1605 (Oom.combine _ _ _ q1623 q1842 q1846) q1847 :); have q1853 := (Oom.combine _ _ _ q1505 q1563 (Oom.combine _ _ _ q1584 q1848 q1852) :);
                                 have q1855 := (Oom.combine _ _ _ q1429 q1460 (Oom.combine _ _ _ q1485 q1853 (And.left q1854)) :); have q1856 := (Oom.combine _ _ _ q1392 (Oom.Laws.L_leRow _ _ q1393) q1855 :);
                                 have q1859 := (Oom.combine _ _ _ q1350 (Oom.combine _ _ _ q1371 q1856 (And.left q1857)) q1858 :); have q1860 := (Oom.combine _ _ _ q477 (Oom.FM.Forward.lift1 _ _ q480 q992)
                                 (Oom.combine _ _ _ q1017 q1324 q1859) :); have q1891 := (Oom.combine _ _ _ q412 (Oom.combine _ _ _ q433 q1860 q1878) q1890 :); have q1892 := (Oom.combine _ _ _ q379
                                 (Oom.FM.Forward.lift1 _ _ q382 q392) q1891 :); have q1893 := (Oom.combine _ _ _ q311 (Oom.FM.Forward.lift1 _ _ q315 q347) q1892 :); have q1894 := (Oom.combine _ _ _ q267
                                 (Oom.FM.Forward.lift1 _ _ q270 q280) q1893 :); have q1895 := (Oom.combine _ _ _ q201 (Oom.FM.Forward.lift1 _ _ q205 q237) q1894 :); have q1896 := (Oom.combine _ _ _ q138
                                 (Oom.FM.Forward.lift1 _ _ q142 q175) q1895 :); have q1897 := (Oom.combine _ _ _ q65 (Oom.FM.Forward.lift1 _ _ q68 q79) q1896 :); (Oom.combine _ _ _ q20 q1897 q1898 :)
                               exact Nat.le_of_not_gt q1899)
      valid := v.valid
      bound := by
        intro w fees w' good mixed safe _ fair cheap out
        refine (v.bound.choose_spec _ _ w fees w' tax good mixed fair out).trans
          (le_trans ?_ left)
        rw [add_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left safe nn) ?_
        exact_mod_cast (le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ cheap) le_rfl) cash) }
  obtain ⟨s', h⟩ := t.layer P s n time
  exact ⟨t.next, s', rfl, rfl, rfl, h⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Tune
