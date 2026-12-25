-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Balance
public import OAI.NumberTheory.HeckeWeil.Flats.Scale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open scoped Classical

abbrev Ticks := Bool → ℕ
/-- All four counters (phase × low/high). -/
abbrev Meter := Bool → Ticks

/-- Second-stage Balance with first-stage counters as side information
the test may depend on. -/
structure Side (L H m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter) (f : ι → ℚ) : Prop where
  low (t : Ticks → ℕ → ℚ) (c : ℤ) :
    (∀ k l, |t k l| ≤ 2 ^ (c + ↑(L * l))) →
      |∑ i, f i * t (μ i false) (μ i true false)| ≤ 2 ^ (c + m)
  high (t : Ticks → ℕ → ℕ → ℚ) (c : ℤ) :
    (∀ k l h, Ent (c - ↑(H * h)) (t k l h)) →
      Ent (c - ↑(L * m)) (∑ i, f i * t (μ i false) (μ i true false) (μ i true true))

variable {m n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {μ : ι → Meter} {ν : κ → Meter} {f : ι → ℚ} {g : κ → ℚ}

namespace Side

variable {L H : ℕ}

theorem mono (h : Side L H m μ f) (le : m ≤ n) :
    Side L H n μ f where
  low t c r := (h.low t c r).trans (pow2_zmono (by omega))
  high t c r := (h.high t c r).mono (by gcongr)

theorem transfer (h : Side L H m μ f)
    (eq : ∀ t : Meter → ℚ,
      ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Side L H m ν g where
  low t c r := by
    rw [eq (fun a => t (a false) (a true false))]
    exact h.low t c r
  high t c r := by
    rw [eq (fun a => t (a false) (a true false) (a true true))]
    exact h.high t c r

theorem fixed (h : Balance L H m (fun i => μ i true false) (fun i => μ i true true) f)
    (k : Ticks) (cst : ∀ i, μ i false = k) : Side L H m μ f where
  low t c r := by simp only [cst]; exact h.low _ _ (r k)
  high t c r := by simp only [cst]; exact h.high _ _ (r k)

/-- Thus we can filter first by earlier counters, then by the new ones. -/
theorem filter (h : Side L H m μ f) (P : Ticks → Prop) [DecidablePred P] :
    Balance L H m (fun i => μ i true false) (fun i => μ i true true)
      (fun i => if P (μ i false) then f i else 0) where
  low t c r := by
    simpa [mul_ite, ite_mul] using h.low
      (fun k l => if P k then t l else 0) c
      (by
        intro k l
        split
        · exact r _
        · rw [abs_zero]; positivity)
  high t c r := by
    simpa [mul_ite, ite_mul] using h.high
      (fun k l u => if P k then t l u else 0) c
      (by
        intro k l u
        split
        · exact r _ _
        · exact Ent.zero)

theorem pair (hf : Side L H m μ f) (hg : Side L H n ν g) :
    Side L H (m + n) (fun p : ι × κ => μ p.1 + ν p.2)
      (fun p => f p.1 * g p.2) := by
  constructor
  · intro t c ht
    let t' k l := ∑ j, g j * t (k + ν j false) (l + ν j true false)
    have hu k l : |t' k l| ≤ 2 ^ (c + n + ↑(L * l)) := by
      rw [add_right_comm]
      apply hg.low (fun z b => t (k + z) (l + b))
      intro z b; simpa only [Nat.mul_add, Nat.cast_add, add_assoc] using ht (k + z) (l + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c + ↑(m + n) = c + n + m by omega]
    exact hf.low t' _ hu
  · intro t c ht
    let t' k l u :=
      ∑ j, g j * t (k + ν j false) (l + ν j true false) (u + ν j true true)
    have hu k l u : Ent (c - ↑(L * n) - ↑(H * u)) (t' k l u) := by
      rw [sub_right_comm]
      apply hg.high (fun z a b => t (k + z) (l + a) (u + b))
      intro z a b
      simpa only [Nat.mul_add, Nat.cast_add, sub_add_eq_sub_sub] using ht (k + z) (l + a) (u + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c - ↑(L * (m + n)) = c - ↑(L * n) - ↑(L * m) by rw [Nat.mul_add]; omega]
    exact hf.high t' _ hu

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Side L H m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Side L H n (fun p : Σ i, J i => t p.1 p.2)
      (fun p => f p.1 p.2) := by
  constructor
  · intro r c hr
    rw [Fintype.sum_sigma]
    exact abs_sum_bits_int (fun i => (h i).low r c hr) (by omega)
  · intro r c hr
    rw [Fintype.sum_sigma]
    exact Ent.sum fun i => ((h i).mono (show m ≤ n by omega)).high r c hr

end Side

section
variable (c : Scale)
def L1 := c.r0 ^ ⌜1000000000⌝
def H1 := c.r0 ^ ⌜3000000000⌝
def L2 := c.r ^ ⌜1000000000⌝
def H2 := c.r ^ ⌜3000000000⌝
def boost := c.r ^ ⌜100000⌝
end

/-- Two Balance conditions, with larger allowed loss in the second.
(Larger, for example, because stage-two bounds are calculated with
stage-one keys fixed, before summing these bounds.) -/
structure Twin (c : Scale) (m : ℕ) {ι : Type} [Fintype ι] (μ : ι → Meter)
    (f : ι → ℚ) : Prop where
  first : Balance (L1 c) (H1 c) m (fun i => μ i false false) (fun i => μ i false true) f
  second : Side (L2 c) (H2 c) (boost c * m) μ f

namespace Twin
variable {c : Scale}

theorem transfer (h : Twin c m μ f)
    (eq : ∀ t : Meter → ℚ, ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Twin c m ν g :=
  ⟨h.first.transfer (fun t => eq (fun a => t (a false false) (a false true))),
    h.second.transfer eq⟩

theorem zero : Twin c m μ (fun _ => 0) where
  first := Balance.zero
  second := {
    low _ _ _ := by
      simp only [zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
    high _ _ _ := by simp [Ent.zero]
  }

theorem pair (hf : Twin c m μ f) (hg : Twin c n ν g) :
    Twin c (m + n) (fun p : ι × κ => μ p.1 + ν p.2)
      (fun p => f p.1 * g p.2) where
  first := hf.first.pair hg.first
  second := by rw [mul_add]; exact hf.second.pair hg.second

theorem unit [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : Ent (-↑m) x) :
    Twin c m (fun _ : ι => 0) (fun _ => x) where
  first := Balance.unit b (e.mono (by gcongr; (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000)
                                               have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q4 := Oom.L (L1 c * m)
                                               have q5 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                               have q7 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (L1 c * m))
                                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               let q10 := Oom.L (L1 c)
                                               have q11 := Oom.fuse_left _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000) rfl
                                               have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               let q18 := Oom.L (c.r0 ^ shield 1000000000)
                                               have q19 := Oom.eq_le _ (L1 c) (@Eq.refl ℕ (c.r0 ^ shield 1000000000))
                                               have q21 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q18 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q19
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q18 q10 _ _ rfl) q17)
                                               have q22 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000000000)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                               have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                               have q24 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L c.r0) (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                               have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q26 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000)
                                               have q27 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q26
                                               have q28 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               let q31 := Oom.L (2 ^ c.R0)
                                               have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) q31 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q31 _ _ _ rfl) q30)
                                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               let q37 := Oom.V (shield 1000000000000000000 * c.M)
                                               have q39 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q37 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q37 _ _ _ rfl) q36)
                                               have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                               have q41 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q43 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                               have q44 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q43
                                               have q45 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q49 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                 Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q47)
                                               have q50 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                               have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q50)
                                               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q51
                                               have q55 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                               have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                                               have q59 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q58)
                                               have q60 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero q59
                                               have q61 := Oom.fuse_neg _ _ _ _ _ _ q44 rfl rfl rfl false false q60
                                               have q62 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q61
                                               have q63 := Oom.fuse_cancel _ _ _ _ _ _ q14 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q62)
                                               have q66 := Oom.fuse_left _ _ _ _ _ _ q8 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q43
                                               have q69 := Oom.fuse_neg _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q65
                                               have q70 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q39 q69)
                                               have q71 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ Oom.miss_zero q70
                                               have q72 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V c.R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q75 := Oom.fuse_neg _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q71
                                               have q76 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 0) (Oom.V c.R0) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                 (@Eq.refl ℕ (2 ^ c.R0))) q75
                                               have q77 := Oom.fuse_cancel _ _ _ _ _ _ q14 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q76)
                                               have q80 := Oom.fuse_left _ _ _ _ _ _ q8 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q43
                                               have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q79
                                               have q84 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q83)
                                               have q85 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ Oom.miss_zero q84
                                               have q86 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q85
                                               have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 999999999) (Oom.L c.r0) Oom.dotZ)))) _ q22 q86
                                               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q14 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 0)
                                                 (@Eq.refl ℤ (Int.ofNat 0))
                                               have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                               have q91 := Oom.fuse_left _ _ _ _ _ _ q8 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000) q26
                                               have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                                               have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q21 q94)
                                               have q96 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero q95
                                               have q97 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q96
                                               have q98 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000001)
                                               have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                               have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q95
                                               let q102 := Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ
                                               let q103 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q4 q102)
                                               have q104 := Oom.FM.Forward.constImp (Oom.Miss false q103) _ q101
                                               have q105 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q112 := fun (q1 : Nat.lt (L1 c * m) m) => have q107 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q108 := (Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl false _
                                                 (Oom.miss_neg false (Int.negSucc 0) rfl) q107 :); have q109 := (Oom.FM.Forward.constImp (Oom.Miss false q103) _ q108 :); have q110 := (Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q10 q102)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)))
                                                 (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q102)) _ q7 q97 q104 q109 :); have q111 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                 (Oom.FM.Forward.toHolds _ _ q110) :); (And.left (Oom.Laws.L_ltRow _ _ q1) q111 :)
                                               exact Nat.le_of_not_gt q112)))
  second := by
    apply Side.fixed _ 0 fun _ => rfl
    apply Balance.mono _ (show m ≤ _ by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := boost c * m
                                         have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000)
                                         have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         let q5 := Oom.L q2
                                         have q6 := Oom.fuse_cancel _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q7 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
                                         have q8 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q7
                                         have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                         have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                         let q11 := Oom.L (boost c)
                                         have q12 := Oom.fuse_left _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) rfl
                                         let q16 := Oom.L (c.r ^ shield 100000)
                                         have q17 := Oom.eq_le _ (boost c) (@Eq.refl ℕ (c.r ^ shield 100000))
                                         have q19 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q17 (@Oom.Order.restore _ _ _ _
                                           (@Oom.Order.step _ _ q16 q11 _ _ rfl) q15)
                                         have q20 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 100000)) _ (shield_eq 100000) (@Eq.refl Bool true)
                                         have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100000)
                                         have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L c.r) (Int.negSucc 99999) (Int.negSucc 0) rfl
                                         have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                         let q26 := Oom.L (2 ^ c.R)
                                         have q28 := fun (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) q26 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                           (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q26 _ _ _ rfl) q25)
                                         let q30 := Oom.V (shield 1000000000000000000 * c.R0)
                                         have q32 := fun (q29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q30 _ _ _ rfl) q29)
                                         have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                         have q34 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                         have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q36 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                         have q37 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q36
                                         have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                         have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         let q42 := Oom.V (shield 1000000000000000000 * c.M)
                                         have q44 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q42 _ _ _ rfl) q41)
                                         have q45 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                         have q49 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                           Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q47)
                                         have q50 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                         have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q50)
                                         have q52 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                         have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q51
                                         have q55 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                         have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                                         have q59 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q58)
                                         have q60 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero q59
                                         have q61 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                         have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q63 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                         have q64 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q63
                                         have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                                         have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q65
                                         have q67 := Oom.fuse_cancel _ _ _ _ _ _ q38 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                                         have q70 := Oom.fuse_left _ _ _ _ _ _ q9 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q63
                                         have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
                                         have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q44 q73)
                                         have q75 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ Oom.miss_zero q74
                                         have q76 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q75
                                         have q77 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q76
                                         have q78 := Oom.fuse_cancel _ _ _ _ _ _ q38 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q77)
                                         have q81 := Oom.fuse_left _ _ _ _ _ _ q9 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q36
                                         have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                         have q85 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q84)
                                         have q86 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q85
                                         have q89 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                         have q92 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q88
                                         have q93 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) (Oom.V c.R) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                           (2 ^ c.R))) q92
                                         have q94 := Oom.fuse_cancel _ _ _ _ _ _ q38 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q93)
                                         have q97 := Oom.fuse_left _ _ _ _ _ _ q9 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q36
                                         have q100 := Oom.fuse_neg _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q96
                                         have q101 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q100)
                                         have q102 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q101
                                         have q105 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q104
                                         have q106 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 99999) (Oom.L c.r) Oom.dotZ)))) _ q20 q105
                                         have q107 := Oom.fuse_cancel _ _ _ _ _ _ q38 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q106)
                                         have q110 := Oom.fuse_left _ _ _ _ _ _ q9 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q112 := @Eq.refl ℤ (Int.ofNat 100000000000000000000000000000000000000000000000000000000000)
                                         have q113 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) q112
                                         have q114 := Oom.fuse_neg _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q109
                                         have q115 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q114)
                                         have q116 := Oom.fuse_cancel _ _ _ _ _ _ q38 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q115
                                         have q119 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q118
                                         have q120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000000001)
                                         have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q122 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000)
                                         have q123 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.negSucc 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q122
                                         have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q115
                                         let q125 := Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ
                                         let q126 := Oom.dot (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q5 q125)
                                         have q127 := Oom.FM.Forward.constImp (Oom.Miss false q126) _ q124
                                         have q128 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                         have q135 := fun (q1 : Nat.lt q2 m) => have q130 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q131 := (Oom.fuse_pos _ _ _ _ _ _ q129 rfl rfl rfl false _
                                           (Oom.miss_neg false (Int.negSucc 0) rfl) q130 :); have q132 := (Oom.FM.Forward.constImp (Oom.Miss false q126) _ q131 :); have q133 := (Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot
                                           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q11 q125)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) (Oom.Miss false
                                           (Oom.dot (Int.negSucc 0) Oom.dotU q125)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) q119 q127 q132 :); have q134 := (Oom.fuse_pos _ _ _ _ _ _ q8 rfl rfl rfl true _ (Oom.miss_neg true
                                           (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q133) :); (And.left (Oom.Laws.L_ltRow _ _ q1) q134 :)
                                         exact Nat.le_of_not_gt q135))
    exact Balance.unit b (e.mono (by gcongr; (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := L2 c * m
                                              have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                              have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q5 := Oom.L q2
                                              have q6 := Oom.fuse_cancel _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q7 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                              have q8 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q7
                                              have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                              have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              let q11 := Oom.L (L2 c)
                                              have q12 := Oom.fuse_left _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000) rfl
                                              let q16 := Oom.L (c.r ^ shield 1000000000)
                                              have q17 := Oom.eq_le _ (L2 c) (@Eq.refl ℕ (c.r ^ shield 1000000000))
                                              have q19 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q17 (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.step _ _ q16 q11 _ _ rfl) q15)
                                              have q20 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 1000000000)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                              have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                              have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L c.r) (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                              have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q24 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                              have q25 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q24
                                              let q27 := Oom.L (2 ^ c.R)
                                              have q29 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) q27 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q27 _ _ _ rfl) q26)
                                              let q31 := Oom.V (shield 1000000000000000000 * c.R0)
                                              have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q31 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q31 _ _ _ rfl) q30)
                                              have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                              have q35 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q37 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                              have q38 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q37
                                              have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                              have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              let q43 := Oom.V (shield 1000000000000000000 * c.M)
                                              have q45 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q43 _ _ _ rfl) q42)
                                              have q46 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                              have q50 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q48)
                                              have q51 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                              have q52 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q51)
                                              have q53 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                              have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q52
                                              have q56 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                              have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                                              have q60 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q59)
                                              have q61 := Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl true _ Oom.miss_zero q60
                                              have q62 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q64 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                              have q65 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q64
                                              have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
                                              have q67 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q66
                                              have q68 := Oom.fuse_cancel _ _ _ _ _ _ q39 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
                                              have q71 := Oom.fuse_left _ _ _ _ _ _ q9 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q64
                                              have q74 := Oom.fuse_neg _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q70
                                              have q75 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q45 q74)
                                              have q76 := Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl true _ Oom.miss_zero q75
                                              have q77 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q76
                                              have q78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q77
                                              have q79 := Oom.fuse_cancel _ _ _ _ _ _ q39 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 0) rfl
                                              have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
                                              have q82 := Oom.fuse_left _ _ _ _ _ _ q9 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q37
                                              have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                                              have q86 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q85)
                                              have q87 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 0) rfl
                                              have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q86
                                              have q90 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                              have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q89
                                              have q94 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 0) (Oom.V c.R) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                (@Eq.refl ℕ (2 ^ c.R))) q93
                                              have q95 := Oom.fuse_cancel _ _ _ _ _ _ q39 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 0) rfl
                                              have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q94)
                                              have q98 := Oom.fuse_left _ _ _ _ _ _ q9 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q37
                                              have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q97
                                              have q102 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q29 q101)
                                              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 0) rfl
                                              have q105 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q102
                                              have q106 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q105
                                              have q107 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 999999999) (Oom.L c.r) Oom.dotZ)))) _ q20 q106
                                              have q108 := Oom.fuse_cancel _ _ _ _ _ _ q39 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q107)
                                              have q111 := Oom.fuse_left _ _ _ _ _ _ q9 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000) q24
                                              have q114 := Oom.fuse_neg _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                              have q115 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q114)
                                              have q116 := Oom.fuse_cancel _ _ _ _ _ _ q39 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q115
                                              have q119 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q118
                                              have q120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000001)
                                              have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q122 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000)
                                              have q123 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q122
                                              have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q115
                                              let q125 := Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ
                                              let q126 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q5 q125)
                                              have q127 := Oom.FM.Forward.constImp (Oom.Miss false q126) _ q124
                                              have q128 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q135 := fun (q1 : Nat.lt q2 m) => have q130 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q131 := (Oom.fuse_pos _ _ _ _ _ _ q129 rfl rfl rfl false _
                                                (Oom.miss_neg false (Int.negSucc 0) rfl) q130 :); have q132 := (Oom.FM.Forward.constImp (Oom.Miss false q126) _ q131 :); have q133 := (Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot
                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q11 q125)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ)))
                                                (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q125)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) q119 q127 q132 :); have q134 := (Oom.fuse_pos _ _ _ _ _ _ q8 rfl rfl rfl true _
                                                (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q133) :); (And.left (Oom.Laws.L_ltRow _ _ q1) q134 :)
                                              exact Nat.le_of_not_gt q135)))

theorem scalar (h : Twin c m μ f) {x : ℚ}
    (b : |x| ≤ 2 ^ n) (e : Ent (-↑n) x) :
    Twin c (n + m) μ (fun i => x * f i) := by
  apply ((unit (ι := Unit) b e).pair h).transfer
  intro t; simp [Fintype.sum_prod_type]

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Twin c m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Twin c n (fun p : Σ i, J i => t p.1 p.2)
      (fun p => f p.1 p.2) where
  first := Balance.sigma (fun i => (h i).first) le
  second := by
    apply Side.sigma (fun i => (h i).second)
    refine le_trans ?_ (Nat.mul_le_mul_left (boost c) le)
    rw [mul_add]
    gcongr
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Nat.clog 2 (Nat.card ι)
     have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000)
     let q4 := Oom.L q2
     have q5 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q6 := Oom.L (boost c * q2)
     have q7 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q8 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
     have q9 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q8
     have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
     let q12 := Oom.L (boost c)
     have q13 := Oom.fuse_left _ _ _ _ _ _ q11 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) rfl
     let q17 := Oom.L (c.r ^ shield 100000)
     have q18 := Oom.eq_le _ (boost c) (@Eq.refl ℕ (c.r ^ shield 100000))
     have q20 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q18 (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q17 q12 _ _ rfl) q16)
     have q21 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 100000)) _ (shield_eq 100000) (@Eq.refl Bool true)
     have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100000)
     have q23 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.L c.r) (Int.negSucc 99999) (Int.negSucc 0) rfl
     have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     let q27 := Oom.L (2 ^ c.R)
     have q29 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) q27 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q27 _ _ _ rfl) q26)
     let q31 := Oom.V (shield 1000000000000000000 * c.R0)
     have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q31 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q31 _ _ _ rfl) q30)
     have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
     have q35 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q37 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
     have q38 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q37
     have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
     let q43 := Oom.V (shield 1000000000000000000 * c.M)
     have q45 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q43 _ _ _ rfl) q42)
     have q46 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q50 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q48)
     have q51 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
     have q52 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q51)
     have q53 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q52
     have q56 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
     have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
     have q60 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q59)
     have q61 := Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl true _ Oom.miss_zero q60
     have q62 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q64 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
     have q65 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q64
     have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
     have q67 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (@shield_eq _)) q66
     have q68 := Oom.fuse_cancel _ _ _ _ _ _ q39 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
     have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
     have q71 := Oom.fuse_left _ _ _ _ _ _ q10 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q64
     have q74 := Oom.fuse_neg _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q70
     have q75 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q45 q74)
     have q76 := Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl true _ Oom.miss_zero q75
     have q77 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q76
     have q78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (@shield_eq _)) q77
     have q79 := Oom.fuse_cancel _ _ _ _ _ _ q39 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
     have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
     have q82 := Oom.fuse_left _ _ _ _ _ _ q10 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q37
     have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
     have q86 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q85)
     have q87 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
     have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q86
     have q90 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q89
     have q94 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 0) (Oom.V c.R) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R))) q93
     have q95 := Oom.fuse_cancel _ _ _ _ _ _ q39 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
     have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q94)
     have q98 := Oom.fuse_left _ _ _ _ _ _ q10 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q37
     have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q97
     have q102 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q29 q101)
     have q103 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
     have q105 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q102
     have q106 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q105
     have q107 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 99999) (Oom.L c.r) Oom.dotZ)))) _ q21 q106
     have q108 := Oom.fuse_cancel _ _ _ _ _ _ q39 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
     have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q107)
     have q111 := Oom.fuse_left _ _ _ _ _ _ q10 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q113 := @Eq.refl ℤ (Int.ofNat 100000000000000000000000000000000000000000000000000000000000)
     have q114 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) q113
     have q115 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
     have q116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q20 q115)
     have q117 := Oom.fuse_cancel _ _ _ _ _ _ q39 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
     have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q116
     have q120 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q119
     have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000000001)
     have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q123 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000)
     have q124 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.negSucc 0) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q123
     have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q116
     let q126 := Oom.dot (Int.negSucc 0) q4 Oom.dotZ
     let q127 := Oom.dot (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q6 q126)
     have q128 := Oom.FM.Forward.constImp (Oom.Miss false q127) _ q125
     have q130 := Oom.fuse_cancel _ _ _ _ _ _ q39 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q136 := fun (q1 : Nat.lt (boost c * q2) q2) => have q129 := (Oom.FM.Forward.toHolds _ _ (And.right (@Oom.Laws.L_ltRow _ q2 q1)) :); have q132 := (Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q129 :); have q133 := (Oom.FM.Forward.constImp (Oom.Miss false q127) _ q132 :); have q134 := (Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
       (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q12 q126)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q126)) _
       (@Oom.Laws.L_mulRow_lo _ q2 _ rfl) q120 q128 q133 :); have q135 := (Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q134) :);
       (And.left (@Oom.Laws.L_ltRow _ q2 q1) q135 :)
     exact Nat.le_of_not_gt q136)

theorem sum {f : κ → ι → ℚ} (h : ∀ j, Twin c m μ (f j))
    (le : Nat.clog 2 (Nat.card κ) + m ≤ n) :
    Twin c n μ (fun i => ∑ j, f j i) := by
  apply (sigma h le).transfer
  intro t
  rw [Fintype.sum_sigma, Finset.sum_comm (f := fun j i => f j i * t (μ i))]
  simp [Finset.sum_mul]

theorem pi {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {μ : ∀ i, J i → Meter}
    (h : ∀ i, Twin c (mass i) (μ i) (f i))
    [Fintype (∀ i, J i)] :
    Twin c (∑ i, mass i) (fun x : ∀ i, J i => ∑ i, μ i (x i))
      (fun x => ∏ i, f i (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact unit (by norm_num) (by simpa using Ent.one)
  · let i : ι := Classical.ofNonempty
    have tail := pi (fun j : {j // j ≠ i} => h j.val)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    apply ((h i).pair tail).transfer
    intro t
    apply Fintype.sum_equiv (Equiv.piSplitAt i J)
    intro x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => μ j (x j)) i]
    rfl
termination_by Fintype.card ι
decreasing_by
  exact Fintype.card_subtype_lt (x := i) (by simp)

set_option maxHeartbeats 4000000 in
/-- Truncate high aggregate counters (of any of the four kinds). -/
theorem cut (h : Twin c m μ f) (b : ℕ) {z : ℕ}
    (le : z + m ≤ c.r0 ^ ⌜500000000⌝ * (b + 1)) :
    Near z (∑ i, f i) (∑ i, if ∀ p q, μ i p q ≤ b then f i else 0) := by
  have h₀ := h.first.cut (z := z + 1) b (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := b + 1
                                             have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q13 := fun (q3 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) => have q6 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q3 q5 :); have q12 := (fun
                                               (q7 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q11 := (Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl false _ (Oom.miss_neg false
                                               (Int.negSucc 0) rfl) q7 :); (q4 q11 :) :); (Oom.pivot _ _ q6 q12 :)
                                             have q14 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                             let q16 := Oom.L q2
                                             let q17 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
                                             let q19 := Oom.dot (Int.negSucc 0) q16 Oom.dotZ
                                             let q20 := Oom.dot (Int.negSucc 0) Oom.dotU q19
                                             let q21 := Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                             let q22 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999997) Oom.dotU q21
                                             have q26 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999998)
                                             have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 999999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q37 := fun (q15 : Oom.Miss false q17 → False) (q18 : Oom.Miss false q20 → Oom.Miss true q22 → False) (q23 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                               (Oom.L 1) Oom.dotZ))) => have q35 := (fun (q25 : Oom.Holds false q17) => have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q23 q25 :); have q34 := (Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); (q18 q29 q34 :) :);
                                               (Oom.pivot _ _ (fun (q24 : Oom.Miss false q17) => q15 q24) q35 :)
                                             have q38 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                             let q40 := Oom.dot (Int.ofNat 1) (Oom.L m) q19
                                             let q41 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999998) Oom.dotU q40
                                             let q43 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L m) (Oom.dot (Int.ofNat 2) q16 Oom.dotZ))
                                             let q44 := Oom.dot (Int.ofNat 1) q16 Oom.dotZ
                                             let q45 := Oom.dot (Int.negSucc 0) (Oom.L m) q44
                                             let q46 := Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                             let q47 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L m) q46)
                                             have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1999999999999999999999999999999999999999999999)
                                             have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q16 (Int.ofNat 2) (Int.negSucc 0) rfl
                                             have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.L m) (Int.negSucc 1) (Int.ofNat 1) rfl
                                             have q55 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999998)
                                             have q56 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999998) (Int.negSucc 0) q55
                                             have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999997)
                                             have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999998) (Int.negSucc 0) rfl
                                             have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                             have q64 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q65 := Oom.fuse_both _ _ _ _ _ _ q64 q16 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.L m) (Int.negSucc 1) (Int.ofNat 1) rfl
                                             have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999998) (Int.negSucc 1999999999999999999999999999999999999999999995) rfl
                                             have q70 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 3999999999999999999999999999999999999999999993)
                                             have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q16 (Int.ofNat 4) (Int.negSucc 0) rfl
                                             have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.L m) (Int.negSucc 3) (Int.ofNat 1) rfl
                                             have q73 := @Eq.refl ℤ (Int.negSucc 3999999999999999999999999999999999999999999992)
                                             have q74 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999999999999999999999999999998) (Int.negSucc 0) q73
                                             have q76 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2999999999999999999999999999999999999999999992)
                                             have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q16 (Int.ofNat 3) (Int.negSucc 0) rfl
                                             have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.L m) (Int.negSucc 2) (Int.ofNat 1) rfl
                                             have q79 := @Eq.refl ℤ (Int.negSucc 2999999999999999999999999999999999999999999991)
                                             have q80 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 5) (Int.negSucc 999999999999999999999999999999999999999999998) (Int.negSucc 0) q79
                                             have q82 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                             have q83 := Oom.fuse_left _ _ _ _ _ _ q82 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q84 := Oom.fuse_both _ _ _ _ _ _ q83 q16 (Int.ofNat 3) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 (Oom.L m) (Int.negSucc 3) (Int.ofNat 1) rfl
                                             have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 6) (Int.negSucc 999999999999999999999999999999999999999999998) (Int.negSucc 3999999999999999999999999999999999999999999989) rfl
                                             have q91 := fun (q39 : Oom.Miss false q20 → Oom.Miss true q41 → Oom.Miss true q22 → False) (q42 : Oom.Miss false q43 → Oom.Miss false q20 → Oom.Miss true (Oom.dot
                                               (Int.ofNat 2) Oom.dotU q45) → Oom.Miss true q47 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L m) (Oom.dot (Int.ofNat 4) q16 Oom.dotZ))) → Oom.Miss true
                                               (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L m) (Oom.dot (Int.ofNat 3) q16 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L m)
                                               (Oom.dot (Int.ofNat 3) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q48 : Oom.Miss false q20) (q49 : Oom.Miss true q22) => have q68 := (Oom.weaken true true
                                               (Int.negSucc 1999999999999999999999999999999999999999999995) (Int.negSucc 999999999999999999999999999999999999999999997) q21 rfl q49 :); have q87 := (Oom.weaken true true
                                               (Int.negSucc 3999999999999999999999999999999999999999999989) (Int.negSucc 999999999999999999999999999999999999999999997) q21 rfl q49 :); have q89 := (fun (q51 : Oom.Holds true q41) =>
                                               have q57 := (Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51 :); have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 rfl rfl rfl true _ (Oom.miss_neg true
                                               (Int.negSucc 0) rfl) q51 :); have q69 := (Oom.fuse_pos _ _ _ _ _ _ q67 rfl rfl rfl true _ q68 q51 :); have q75 := (Oom.fuse_pos _ _ _ _ _ _ q74 rfl rfl rfl true _ (Oom.miss_neg true
                                               (Int.negSucc 0) rfl) q51 :); have q81 := (Oom.fuse_pos _ _ _ _ _ _ q80 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51 :);
                                               have q88 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ q87 q51 :); (q42 q57 q48 q62 q69 q75 q81 q88 :) :); (Oom.pivot _ _ (fun (q50 : Oom.Miss true q41) => q39 q48 q50 q49) q89 :)
                                             let q93 := Oom.dot (Int.ofNat 1) (Oom.L z) q19
                                             let q94 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999997) Oom.dotU q93
                                             let q96 := Oom.dot (Int.negSucc 0) (Oom.L z) q44
                                             have q103 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1999999999999999999999999999999999999999999997)
                                             have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q16 (Int.ofNat 2) (Int.negSucc 0) rfl
                                             have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.L z) (Int.negSucc 1) (Int.ofNat 1) rfl
                                             have q106 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999996)
                                             have q107 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999997) (Int.negSucc 0) q106
                                             have q109 := Oom.fuse_both _ _ _ _ _ _ q63 q16 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q110 := Oom.fuse_left _ _ _ _ _ _ q109 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 (Oom.L z) (Int.negSucc 1) (Int.ofNat 1) rfl
                                             have q112 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999994)
                                             have q113 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999997) (Int.negSucc 1999999999999999999999999999999999999999999994) q112
                                             have q116 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999996)
                                             have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 (Oom.L z) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999997) (Int.negSucc 0) rfl
                                             have q122 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.L z) (Int.negSucc 1) (Int.ofNat 1) rfl
                                             have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999997) (Int.negSucc 1999999999999999999999999999999999999999999993) rfl
                                             have q126 := fun (q92 : Oom.Miss false q20 → Oom.Miss true q41 → Oom.Miss true q94 → Oom.Miss true q22 → False) (q95 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1)
                                               (Oom.L z) (Oom.dot (Int.ofNat 2) q16 Oom.dotZ))) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L z) (Oom.dot (Int.ofNat 1)
                                               (Oom.L m) q44))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q96) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L z) q46)) → False)
                                               (q97 : Oom.Miss false q20) (q98 : Oom.Miss true q41) (q99 : Oom.Miss true q22) => have q101 := (fun (q100 : Oom.Miss true q94) => q92 q97 q98 q100 q99 :); have q114 := (Oom.weaken true true
                                               (Int.negSucc 1999999999999999999999999999999999999999999994) (Int.negSucc 999999999999999999999999999999999999999999998) q40 rfl q98 :); have q121 := (Oom.weaken true true
                                               (Int.negSucc 1999999999999999999999999999999999999999999993) (Int.negSucc 999999999999999999999999999999999999999999997) q21 rfl q99 :); have q125 := (fun (q102 : Oom.Holds true q94) =>
                                               have q108 := (Oom.fuse_pos _ _ _ _ _ _ q107 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q102 :); have q115 := (Oom.fuse_pos _ _ _ _ _ _ q113 rfl rfl rfl true _ q114 q102 :);
                                               have q120 := (Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q102 :); have q124 := (Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q121 q102 :); (q95 q108 q97 q115 q120 q124 :) :); (Oom.pivot _ _ q101 q125 :)
                                             let q128 := Oom.V c.R0
                                             let q129 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q128 Oom.dotZ)
                                             have q137 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000) (Int.ofNat 1000000000000000000000000000000000000000000001)
                                             have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q128 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                             have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                             have q141 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000) (Int.ofNat 1)
                                             have q142 := Oom.fuse_left _ _ _ _ _ _ q141 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q143 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q128 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                             have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999998) rfl
                                             have q147 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q128 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                             have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999997) rfl
                                             have q151 := Oom.fuse_left _ _ _ _ _ _ q141 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q128 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                             have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999997) rfl
                                             have q158 := fun (q127 : Oom.Miss false q129 → False) (q130 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                               (Int.negSucc 999999999) q128 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q40)) → Oom.Miss true (Oom.dot
                                               (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q93)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q21)) → False)
                                               (q131 : Oom.Miss false q20) (q132 : Oom.Miss true q41) (q133 : Oom.Miss true q94) (q134 : Oom.Miss true q22) => have q156 := (fun (q136 : Oom.Holds false q129) =>
                                               have q140 := (Oom.fuse_pos _ _ _ _ _ _ q139 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q136 :); have q146 := (Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ q132 q136 :);
                                               have q150 := (Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q133 q136 :);
                                               have q155 := (Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl true _ q134 q136 :); (q130 q140 q131 q146 q150 q155 :) :); (Oom.pivot _ _ (fun (q135 : Oom.Miss false q129) => q127 q135) q156 :)
                                             let q160 := Oom.V (shield 1000000000000000000 * c.M)
                                             have q162 := fun (q159 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.negSucc 0) q160 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q160 q128 _ _ rfl) q159)
                                             have q163 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q160 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q166 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                             have q167 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q166
                                             have q168 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                             have q169 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                             have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q160 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q166
                                             have q172 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                             have q176 := fun (q174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                               Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q174)
                                             have q177 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                             have q178 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q177)
                                             have q179 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                             have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q178
                                             have q182 := Oom.fuse_left _ _ _ _ _ _ q163 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                             have q185 := Oom.fuse_neg _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q181
                                             have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q176 q185)
                                             have q187 := Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl true _ Oom.miss_zero q186
                                             have q188 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q187
                                             have q189 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q160 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q188
                                             have q190 := Oom.fuse_cancel _ _ _ _ _ _ q8 q160 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                             have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q189)
                                             have q193 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q192
                                             let q195 := Oom.L (L1 c)
                                             let q196 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q195 (Oom.dot (Int.negSucc 999999999) q128 Oom.dotZ))
                                             have q205 := Oom.fuse_right _ _ _ _ _ _ q8 q128 (Int.negSucc 999999999) (Int.negSucc 999999999) rfl
                                             have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q195 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q209 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q210 := Oom.fuse_left _ _ _ _ _ _ q209 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q211 := Oom.fuse_right _ _ _ _ _ _ q210 q128 (Int.negSucc 999999999) (Int.negSucc 999999999) rfl
                                             have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q195 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                             have q215 := Oom.fuse_left _ _ _ _ _ _ q209 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q216 := Oom.fuse_right _ _ _ _ _ _ q215 q128 (Int.negSucc 999999999) (Int.negSucc 999999999) rfl
                                             have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q195 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                             have q220 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q221 := Oom.fuse_left _ _ _ _ _ _ q220 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q222 := Oom.fuse_right _ _ _ _ _ _ q221 q128 (Int.negSucc 999999999) (Int.negSucc 999999999) rfl
                                             have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q195 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                             have q228 := fun (q194 : Oom.Miss false q196 → False) (q197 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q195 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true
                                               (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q195 q40)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q195 q93)) → Oom.Miss true (Oom.dot
                                               (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q195 q21)) → False) (q198 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 Oom.dotZ)))
                                               (q199 : Oom.Miss false q20) (q200 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q40))) (q201 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                               (Int.negSucc 999999999) q128 q93))) (q202 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q21))) => have q226 := (fun (q204 : Oom.Holds false q196) =>
                                               have q208 := (Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q198 q204 :);
                                               have q214 := (Oom.fuse_pos _ _ _ _ _ _ q213 rfl rfl rfl true _ q200 q204 :); have q219 := (Oom.fuse_pos _ _ _ _ _ _ q218 rfl rfl rfl true _ q201 q204 :);
                                               have q225 := (Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl true _ q202 q204 :); (q197 q208 q199 q214 q219 q225 :) :); (Oom.pivot _ _ (fun (q203 : Oom.Miss false q196) => q194 q203) q226 :)
                                             let q230 := Oom.L (c.r0 ^ shield 1000000000)
                                             have q231 := Oom.eq_le _ (L1 c) (@Eq.refl ℕ (c.r0 ^ shield 1000000000))
                                             have q233 := fun (q229 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q195 (Oom.dot (Int.negSucc 0) q230 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q231
                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q230 q195 _ _ rfl) q229)
                                             have q234 := Oom.fuse_right _ _ _ _ _ _ q163 q128 (Int.negSucc 999999999) (Int.ofNat 1000000000) rfl
                                             have q235 := Oom.fuse_left _ _ _ _ _ _ q234 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q195 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q238 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000000000)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                             have q239 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                             have q240 := Oom.fuse_right _ _ _ _ _ _ q239 q128 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                             let q241 := Oom.L c.r0
                                             have q242 := Oom.fuse_left _ _ _ _ _ _ q240 q241 (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                             have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             let q246 := Oom.L (2 ^ c.R0)
                                             have q248 := fun (q245 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q241 (Oom.dot (Int.negSucc 0) q246 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                               (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q246 q241 _ _ rfl) q245)
                                             have q249 := Oom.fuse_right _ _ _ _ _ _ q163 q128 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q250 := Oom.fuse_left _ _ _ _ _ _ q249 q246 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q241 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q253 := Oom.fuse_cancel _ _ _ _ _ _ q8 q128 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q246 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q256 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q246 (Oom.dot (Int.negSucc 0) q128 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                                             have q257 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q256
                                             have q258 := Oom.fuse_neg _ _ _ _ _ _ q252 rfl rfl rfl false false q257
                                             have q259 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q248 q258)
                                             have q260 := Oom.fuse_cancel _ _ _ _ _ _ q253 q241 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q262 := Oom.fuse_pos _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q259
                                             have q263 := Oom.fuse_neg _ _ _ _ _ _ q244 rfl rfl rfl false false q262
                                             have q264 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.negSucc 999999999) q241 Oom.dotZ)))) _ q238 q263
                                             have q265 := Oom.fuse_cancel _ _ _ _ _ _ q8 q128 (Int.ofNat 1000000000) (Int.negSucc 999999999) rfl
                                             have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q268 := Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q264)
                                             have q269 := Oom.fuse_neg _ _ _ _ _ _ q237 rfl rfl rfl false false q268
                                             let q271 := Oom.L (L1 c * q2)
                                             let q272 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q271 (Oom.dot (Int.negSucc 0) q195 q19))
                                             let q274 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ))
                                             have q283 := Oom.fuse_right _ _ _ _ _ _ q8 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q284 := Oom.fuse_left _ _ _ _ _ _ q283 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q285 := Oom.fuse_right _ _ _ _ _ _ q284 q195 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q271 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                             have q289 := Oom.fuse_left _ _ _ _ _ _ q283 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q290 := Oom.fuse_right _ _ _ _ _ _ q289 q195 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q271 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                             have q294 := Oom.fuse_right _ _ _ _ _ _ q220 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q295 := Oom.fuse_right _ _ _ _ _ _ q294 q195 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 q271 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                             have q300 := fun (q270 : Oom.Miss false q272 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q195 Oom.dotZ)) → Oom.Miss false q20 → False)
                                               (q273 : Oom.Miss true q274 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ))) → Oom.Miss true (Oom.dot
                                               (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q275 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) q195 Oom.dotZ))) (q276 : Oom.Miss false q20) (q277 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q195 q40))) (q278 : Oom.Miss true (Oom.dot
                                               (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q195 q93))) (q279 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q195 q21))) => have q281 := (fun
                                               (q280 : Oom.Miss false q272) => q270 q280 q275 q276 :); have q299 := (fun (q282 : Oom.Holds false q272) => have q288 := (Oom.fuse_pos _ _ _ _ _ _ q287 rfl rfl rfl true _ q277 q282 :);
                                               have q293 := (Oom.fuse_pos _ _ _ _ _ _ q292 rfl rfl rfl true _ q278 q282 :); have q298 := (Oom.fuse_pos _ _ _ _ _ _ q297 rfl rfl rfl true _ q279 q282 :); (q273 q288 q293 q298 :) :);
                                               (Oom.pivot _ _ q281 q299 :)
                                             have q301 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (L1 c * q2))
                                             let q303 := Oom.dot (Int.negSucc 0) q271 Oom.dotZ
                                             let q304 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (z + 1)) q303)
                                             have q312 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q313 := Oom.fuse_right _ _ _ _ _ _ q312 q271 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                             have q317 := Oom.fuse_right _ _ _ _ _ _ q220 q271 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                             have q322 := fun (q302 : Oom.Miss true q304 → Oom.Miss true q274 → False) (q305 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1)) (Oom.dot (Int.ofNat 1)
                                               (Oom.L z) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q306 : Oom.Miss true q274)
                                               (q307 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ)))) (q308 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) => have q310 := (fun (q309 : Oom.Miss true q304) => q302 q309 q306 :); have q321 := (fun (q311 : Oom.Holds true q304) =>
                                               have q316 := (Oom.fuse_pos _ _ _ _ _ _ q315 rfl rfl rfl false _ q307 q311 :); have q320 := (Oom.fuse_pos _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q308 q311 :); (q305 q316 q320 :) :); (Oom.pivot _ _ q310 q321 :)
                                             let q324 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (z + 1 + m)) q303)
                                             have q330 := Oom.fuse_right _ _ _ _ _ _ q8 q271 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q331 := Oom.fuse_left _ _ _ _ _ _ q330 (Oom.L (z + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 (Oom.L (z + 1 + m)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q335 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q336 := Oom.fuse_right _ _ _ _ _ _ q335 q271 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 (Oom.L (z + 1 + m)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q342 := fun (q323 : Oom.Miss true q324 → False) (q325 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1 + m)) (Oom.dot (Int.ofNat 1) (Oom.L
                                               (z + 1)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1 + m)) (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ))) → False)
                                               (q326 : Oom.Miss true q304) (q327 : Oom.Miss true q274) => have q340 := (fun (q329 : Oom.Holds true q324) => have q334 := (Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl false _ q326 q329 :);
                                               have q339 := (Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl false _ q327 q329 :); (q325 q334 q339 :) :); (Oom.pivot _ _ (fun (q328 : Oom.Miss true q324) => q323 q328) q340 :)
                                             have q346 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (z + 1 + m)))
                                             have q347 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (z + 1)))
                                             let q352 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q128 q96)
                                             have q361 := Oom.fuse_nil (Int.ofNat 500000000) (Int.ofNat 1000000000) (Int.ofNat 500000000)
                                             have q362 := Oom.fuse_right _ _ _ _ _ _ q361 q16 (Int.ofNat 1) (Int.ofNat 2) rfl
                                             have q363 := Oom.fuse_right _ _ _ _ _ _ q362 (Oom.L z) (Int.negSucc 0) (Int.negSucc 1) rfl
                                             have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q367 := Oom.fuse_both _ _ _ _ _ _ q361 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q368 := Oom.fuse_left _ _ _ _ _ _ q367 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q369 := Oom.fuse_right _ _ _ _ _ _ q368 (Oom.L z) (Int.negSucc 0) (Int.negSucc 1) rfl
                                             have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                             have q373 := Oom.fuse_both _ _ _ _ _ _ q367 (Oom.L z) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) rfl
                                             have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                             have q377 := Oom.fuse_left _ _ _ _ _ _ q361 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q378 := Oom.fuse_both _ _ _ _ _ _ q377 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q379 := Oom.fuse_right _ _ _ _ _ _ q378 (Oom.L z) (Int.negSucc 0) (Int.negSucc 1) rfl
                                             have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) rfl
                                             have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                             have q385 := fun (q351 : Oom.Miss false q352 → False) (q353 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                               (Int.negSucc 999999999) q128 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q40)) → Oom.Miss true (Oom.dot
                                               (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q93)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q21)) → False) (q354 : Oom.Miss false
                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L z) (Oom.dot (Int.ofNat 2) q16 Oom.dotZ)))) (q355 : Oom.Miss false q20) (q356 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
                                               (Oom.dot (Int.negSucc 1) (Oom.L z) (Oom.dot (Int.ofNat 1) (Oom.L m) q44)))) (q357 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q96)) (q358 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
                                               (Oom.dot (Int.negSucc 1) (Oom.L z) q46))) => have q383 := (fun (q360 : Oom.Holds false q352) => have q366 := (Oom.fuse_pos _ _ _ _ _ _ q365 rfl rfl rfl false _ q354 q360 :);
                                               have q372 := (Oom.fuse_pos _ _ _ _ _ _ q371 rfl rfl rfl true _ q356 q360 :); have q376 := (Oom.fuse_pos _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) true _ q357 q360 :); have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl true _ q358 q360 :); (q353 q366 q355 q372 q376 q382 :) :);
                                               (Oom.pivot _ _ (fun (q359 : Oom.Miss false q352) => q351 q359) q383 :)
                                             let q387 := Oom.L (c.r0 ^ shield 500000000 * q2)
                                             let q388 := Oom.dot (Int.ofNat 500000000) q128 q44
                                             let q389 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q387 q388)
                                             have q394 := Oom.fuse_right _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q395 := Oom.fuse_left _ _ _ _ _ _ q394 (Oom.L z) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q396 := Oom.fuse_right _ _ _ _ _ _ q395 q128 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                             have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q387 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q402 := fun (q386 : Oom.Miss false q389 → False) (q390 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q387 (Oom.dot (Int.negSucc 0) (Oom.L z) Oom.dotZ))) → False)
                                               (q391 : Oom.Miss false q352) => have q400 := (fun (q393 : Oom.Holds false q389) => have q399 := (Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl false _ q391 q393 :); (q390 q399 :) :);
                                               (Oom.pivot _ _ (fun (q392 : Oom.Miss false q389) => q386 q392) q400 :)
                                             have q403 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000 * q2))
                                             have q404 := Oom.fuse_cancel _ _ _ _ _ _ q163 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q405 := Oom.fuse_right _ _ _ _ _ _ q404 q128 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                             let q406 := Oom.L (c.r0 ^ shield 500000000)
                                             have q407 := Oom.fuse_left _ _ _ _ _ _ q405 q406 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q387 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q410 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000)) _ (shield_eq 500000000) (@Eq.refl Bool true)
                                             have q411 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500000000)
                                             have q412 := Oom.fuse_right _ _ _ _ _ _ q411 q128 (Int.ofNat 500000000) (Int.negSucc 0) rfl
                                             have q413 := Oom.fuse_left _ _ _ _ _ _ q412 q241 (Int.ofNat 500000000) (Int.ofNat 1) rfl
                                             have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q406 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q416 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                             have q417 := Oom.fuse_right _ _ _ _ _ _ q163 q128 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q418 := Oom.fuse_left _ _ _ _ _ _ q417 q246 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q241 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q421 := Oom.fuse_cancel _ _ _ _ _ _ q8 q128 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 q246 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q424 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q246 (Oom.dot (Int.ofNat 1) q128 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                                             have q425 := Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q424
                                             have q426 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q425
                                             have q427 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q241 (Oom.dot (Int.ofNat 1) q246 Oom.dotZ)))) _ q416 q426
                                             have q428 := Oom.fuse_cancel _ _ _ _ _ _ q421 q241 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q430 := Oom.fuse_pos _ _ _ _ _ _ q429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q427)
                                             have q431 := Oom.fuse_neg _ _ _ _ _ _ q415 rfl rfl rfl false false q430
                                             have q432 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 500000000000000000000000000000000000000000001)
                                             have q433 := Oom.fuse_cancel _ _ _ _ _ _ q432 q128 (Int.negSucc 499999999) (Int.ofNat 1) rfl
                                             have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                             have q435 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q162 q193)
                                             have q436 := Oom.fuse_pos _ _ _ _ _ _ q434 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q435
                                             have q437 := Oom.fuse_right _ _ _ _ _ _ q163 q128 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                             have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q406 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q440 := Oom.fuse_neg _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q436
                                             have q441 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q406 (Oom.dot (Int.ofNat 500000000) q241 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q406 Oom.dotZ))) _ q410 q431 q440
                                             have q442 := Oom.fuse_cancel _ _ _ _ _ _ q8 q128 (Int.negSucc 499999999) (Int.ofNat 500000000) rfl
                                             have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q406 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q445 := Oom.fuse_pos _ _ _ _ _ _ q444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q441)
                                             have q446 := Oom.fuse_neg _ _ _ _ _ _ q409 rfl rfl rfl false false q445
                                             have q447 := Oom.fuse_right _ _ _ _ _ _ q163 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q448 := Oom.fuse_right _ _ _ _ _ _ q447 q128 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                             have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q387 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                             have q451 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 1)
                                             have q452 := Oom.fuse_left _ _ _ _ _ _ q451 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q128 (Int.negSucc 499999999) (Int.ofNat 1) rfl
                                             have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000000000000000000000000000000) rfl
                                             have q455 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000)
                                             have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q458 := Oom.fuse_pos _ _ _ _ _ _ q457 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base b))
                                             have q459 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                             have q460 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) q459
                                             have q461 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 500000000000000000000000000000000000000000000) rfl
                                             have q464 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q458 q460
                                             have q465 := Oom.fuse_pos _ _ _ _ _ _ q454 rfl rfl rfl true _ q464 q435
                                             have q466 := Oom.fuse_neg _ _ _ _ _ _ q450 rfl rfl rfl false false q465
                                             have q467 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q387 (Oom.dot (Int.ofNat 1) q406 q44)))) (Oom.Miss false (Oom.dot
                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q387 Oom.dotZ))) _ (And.left q403) q446 q466
                                             let q469 := Oom.L (z + m)
                                             have q471 := fun (q468 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q387 (Oom.dot (Int.negSucc 0) q469 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ le
                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q469 q387 _ _ rfl) q468)
                                             have q472 := Oom.fuse_right _ _ _ _ _ _ q163 (Oom.L z) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q473 := Oom.fuse_left _ _ _ _ _ _ q472 q469 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q387 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q476 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
                                             have q477 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q469 (Oom.dot (Int.negSucc 0) (Oom.L z) Oom.dotZ))) q476
                                             have q478 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L z) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q469 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q481 := Oom.fuse_pos _ _ _ _ _ _ q480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q477
                                             have q482 := Oom.fuse_neg _ _ _ _ _ _ q475 rfl rfl rfl false false q481
                                             have q483 := Oom.combine _ _ _ q402 q467 (Oom.FM.Forward.lift1 _ _ q471 q482)
                                             let q486 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L z) (Oom.dot (Int.negSucc 1) (Oom.L m) q44))
                                             have q499 := Oom.fuse_both _ _ _ _ _ _ q63 q16 (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 4) rfl
                                             have q500 := Oom.fuse_right _ _ _ _ _ _ q499 (Oom.L m) (Int.negSucc 1) (Int.negSucc 3) rfl
                                             have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 (Oom.L z) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                             have q504 := Oom.fuse_both _ _ _ _ _ _ q63 q16 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3) rfl
                                             have q505 := Oom.fuse_both _ _ _ _ _ _ q504 (Oom.L m) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 2) rfl
                                             have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 (Oom.L z) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                             have q509 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                             have q510 := Oom.fuse_both _ _ _ _ _ _ q509 q16 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q511 := Oom.fuse_right _ _ _ _ _ _ q510 (Oom.L m) (Int.negSucc 1) (Int.negSucc 0) rfl
                                             have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 (Oom.L z) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2) rfl
                                             have q515 := Oom.fuse_both _ _ _ _ _ _ q64 q16 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3) rfl
                                             have q516 := Oom.fuse_right _ _ _ _ _ _ q515 (Oom.L m) (Int.negSucc 1) (Int.negSucc 3) rfl
                                             have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 (Oom.L z) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                             have q521 := fun (q485 : Oom.Miss false q43 → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q45) → Oom.Miss true q486 → Oom.Miss true q47 → False) (q487 : Oom.Miss false
                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L z) (Oom.dot (Int.ofNat 2) q16 Oom.dotZ))) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                               (Int.negSucc 1) (Oom.L z) (Oom.dot (Int.ofNat 1) (Oom.L m) q44))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q96) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1)
                                               (Oom.L z) q46)) → False) (q488 : Oom.Miss false q43) (q489 : Oom.Miss false q20) (q490 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q45)) (q491 : Oom.Miss true q47) (q492 : Oom.Miss true
                                               (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L m) (Oom.dot (Int.ofNat 4) q16 Oom.dotZ)))) (q493 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 2)
                                               (Oom.L m) (Oom.dot (Int.ofNat 3) q16 Oom.dotZ)))) (q494 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L m) (Oom.dot (Int.ofNat 3) q16 (Oom.dot (Int.ofNat 1)
                                               (Oom.L 1) Oom.dotZ))))) => have q496 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 2) q45 rfl q490 :); have q497 := (fun (q495 : Oom.Miss true q486) => q485 q488 q489 q496 q495 q491 :);
                                               have q520 := (fun (q498 : Oom.Holds true q486) => have q503 := (Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl false _ q492 q498 :);
                                               have q508 := (Oom.fuse_pos _ _ _ _ _ _ q507 rfl rfl rfl true _ q493 q498 :); have q514 := (Oom.fuse_pos _ _ _ _ _ _ q513 rfl rfl rfl true _ q490 q498 :);
                                               have q519 := (Oom.fuse_pos _ _ _ _ _ _ q518 rfl rfl rfl true _ q494 q498 :); (q487 q503 q489 q508 q514 q519 :) :); (Oom.pivot _ _ q497 q520 :)
                                             let q523 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q128 q45)
                                             have q532 := Oom.fuse_right _ _ _ _ _ _ q362 (Oom.L m) (Int.negSucc 0) (Int.negSucc 1) rfl
                                             have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 499999999))
                                             have q536 := Oom.fuse_both _ _ _ _ _ _ q367 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) rfl
                                             have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                             have q540 := Oom.fuse_right _ _ _ _ _ _ q367 (Oom.L m) (Int.negSucc 0) (Int.negSucc 1) rfl
                                             have q541 := Oom.fuse_left _ _ _ _ _ _ q540 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                             have q545 := Oom.fuse_right _ _ _ _ _ _ q378 (Oom.L m) (Int.negSucc 0) (Int.negSucc 1) rfl
                                             have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q128 (Int.negSucc 999999999) (Int.ofNat 500000000) rfl
                                             have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                             have q551 := fun (q522 : Oom.Miss false q523 → False) (q524 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                               (Int.negSucc 999999999) q128 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q40)) → Oom.Miss true (Oom.dot
                                               (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q93)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q128 q21)) → False)
                                               (q525 : Oom.Miss false q43) (q526 : Oom.Miss false q20) (q527 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q45)) (q528 : Oom.Miss true q486) (q529 : Oom.Miss true q47) => have q549 := (fun
                                               (q531 : Oom.Holds false q523) => have q535 := (Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q525 q531 :);
                                               have q539 := (Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q527 q531 :);
                                               have q544 := (Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl true _ q528 q531 :); have q548 := (Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) true _ q529 q531 :); (q524 q535 q526 q539 q544 q548 :) :); (Oom.pivot _ _ (fun (q530 : Oom.Miss false q523) => q522 q530) q549 :)
                                             let q553 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q469 (Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ))
                                             have q558 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q559 := Oom.fuse_right _ _ _ _ _ _ q558 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q560 := Oom.fuse_left _ _ _ _ _ _ q559 q128 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                             have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q469 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q566 := fun (q552 : Oom.Miss false q553 → False) (q554 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q469 q388)) → False) (q555 : Oom.Miss false q523) =>
                                               have q564 := (fun (q557 : Oom.Holds false q553) => have q563 := (Oom.fuse_pos _ _ _ _ _ _ q562 rfl rfl rfl false _ q555 q557 :); (q554 q563 :) :);
                                               (Oom.pivot _ _ (fun (q556 : Oom.Miss false q553) => q552 q556) q564 :)
                                             have q567 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
                                             have q573 := Oom.fuse_right _ _ _ _ _ _ q394 q128 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                             have q574 := Oom.fuse_left _ _ _ _ _ _ q573 q469 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q575 := Oom.fuse_cancel _ _ _ _ _ _ q574 q387 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q580 := fun (q568 : Oom.Miss false q389 → False) (q569 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q387 (Oom.dot (Int.negSucc 0) q469 Oom.dotZ))) → False)
                                               (q570 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q469 q388))) => have q578 := (fun (q572 : Oom.Holds false q389) =>
                                               have q577 := (Oom.fuse_pos _ _ _ _ _ _ q576 rfl rfl rfl false _ q570 q572 :); (q569 q577 :) :); (Oom.pivot _ _ (fun (q571 : Oom.Miss false q389) => q568 q571) q578 :)
                                             have q581 := Oom.combine _ _ _ q566 q567 (Oom.combine _ _ _ q580 q467 q471)
                                             have q584 := fun (q1 : Nat.lt (L1 c * q2) (z + 1 + m)) => have q345 := (fun (q343 : Oom.Miss true q324) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                               (@Oom.Order.step _ _ q271 _ _ q303 rfl) q343) :); have q348 := (Oom.combine _ _ _ q322 (Oom.combine _ _ _ q342 q345 q346) q347 :); have q349 := (Oom.combine _ _ _ q228
                                               (Oom.FM.Forward.lift1 _ _ q233 q269) (Oom.combine _ _ _ q300 q301 q348) :); have q350 := (Oom.combine _ _ _ q158 (Oom.FM.Forward.lift1 _ _ q162 q193) q349 :);
                                               have q484 := (Oom.combine _ _ _ q126 q350 (Oom.combine _ _ _ q385 q483 q349) :); have q582 := (Oom.combine _ _ _ q521 (Oom.combine _ _ _ q551 q581 q349) (Oom.combine _ _ _ q385 q483 q349) :);
                                               have q583 := (Oom.combine _ _ _ q37 q38 (Oom.combine _ _ _ q91 q484 q582) :); (Oom.combine _ _ _ q13 q14 q583 :)
                                             exact Nat.le_of_not_gt q584)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := b + 1
                                                                                have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q13 := fun (q3 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q4 : Oom.Miss false (Oom.dot
                                                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) => have q6 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                                                                  (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q3 q5 :); have q12 := (fun (q7 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L 1) Oom.dotZ))) => have q11 := (Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q7 :); (q4 q11 :) :);
                                                                                  (Oom.pivot _ _ q6 q12 :)
                                                                                have q14 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                                                let q16 := Oom.L q2
                                                                                let q17 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
                                                                                let q19 := Oom.dot (Int.negSucc 0) q16 Oom.dotZ
                                                                                let q20 := Oom.dot (Int.negSucc 0) Oom.dotU q19
                                                                                let q21 := Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                                                let q22 := Oom.dot (Int.negSucc 2999999999999999999999999999999999999999999997) Oom.dotU q21
                                                                                have q26 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2999999999999999999999999999999999999999999998)
                                                                                have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 2999999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q37 := fun (q15 : Oom.Miss false q17 → False) (q18 : Oom.Miss false q20 → Oom.Miss true q22 → False) (q23 : Oom.Miss false (Oom.dot
                                                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q35 := (fun (q25 : Oom.Holds false q17) =>
                                                                                  have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q23 q25 :);
                                                                                  have q34 := (Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); (q18 q29 q34 :) :);
                                                                                  (Oom.pivot _ _ (fun (q24 : Oom.Miss false q17) => q15 q24) q35 :)
                                                                                have q38 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                                                                let q40 := Oom.dot (Int.ofNat 1) (Oom.L z) q19
                                                                                let q41 := Oom.dot (Int.negSucc 2999999999999999999999999999999999999999999997) Oom.dotU q40
                                                                                let q43 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L z) (Oom.dot (Int.ofNat 6) q16 Oom.dotZ))
                                                                                let q44 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 4) (Oom.L z) (Oom.dot (Int.ofNat 5) q16 Oom.dotZ))
                                                                                let q45 := Oom.dot (Int.ofNat 5) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                                                let q46 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L z) q45)
                                                                                let q47 := Oom.dot (Int.ofNat 3) q16 Oom.dotZ
                                                                                have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 17999999999999999999999999999999999999999999989)
                                                                                have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q16 (Int.ofNat 6) (Int.negSucc 0) rfl
                                                                                have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.L z) (Int.negSucc 5) (Int.ofNat 1) rfl
                                                                                have q55 := @Eq.refl ℤ (Int.negSucc 17999999999999999999999999999999999999999999988)
                                                                                have q56 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.negSucc 0) (Int.negSucc 2999999999999999999999999999999999999999999997) (Int.negSucc 0) q55
                                                                                have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 14999999999999999999999999999999999999999999988)
                                                                                have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q16 (Int.ofNat 5) (Int.negSucc 0) rfl
                                                                                have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.L z) (Int.negSucc 4) (Int.ofNat 1) rfl
                                                                                have q61 := @Eq.refl ℤ (Int.negSucc 14999999999999999999999999999999999999999999987)
                                                                                have q62 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 2) (Int.negSucc 2999999999999999999999999999999999999999999997) (Int.negSucc 0) q61
                                                                                have q64 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 1)
                                                                                have q65 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q66 := Oom.fuse_both _ _ _ _ _ _ q65 q16 (Int.ofNat 5) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.L z) (Int.negSucc 5) (Int.ofNat 1) rfl
                                                                                have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 2) (Int.negSucc 2999999999999999999999999999999999999999999997)
                                                                                  (Int.negSucc 17999999999999999999999999999999999999999999985) rfl
                                                                                have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 24) (Int.ofNat 71999999999999999999999999999999999999999999947)
                                                                                have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q16 (Int.ofNat 24) (Int.negSucc 0) rfl
                                                                                have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L z) (Int.negSucc 23) (Int.ofNat 1) rfl
                                                                                have q74 := @Eq.refl ℤ (Int.negSucc 71999999999999999999999999999999999999999999946)
                                                                                have q75 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 5) (Int.negSucc 2999999999999999999999999999999999999999999997) (Int.negSucc 0) q74
                                                                                have q77 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 8999999999999999999999999999999999999999999993)
                                                                                have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q16 (Int.ofNat 3) (Int.negSucc 0) rfl
                                                                                have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 (Oom.L z) (Int.negSucc 2) (Int.ofNat 1) rfl
                                                                                have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 1) (Int.negSucc 2999999999999999999999999999999999999999999997) (Int.negSucc 0) rfl
                                                                                have q82 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 23) (Int.ofNat 68999999999999999999999999999999999999999999946)
                                                                                have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q16 (Int.ofNat 23) (Int.negSucc 0) rfl
                                                                                have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L z) (Int.negSucc 22) (Int.ofNat 1) rfl
                                                                                have q85 := @Eq.refl ℤ (Int.negSucc 68999999999999999999999999999999999999999999945)
                                                                                have q86 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 8) (Int.negSucc 2999999999999999999999999999999999999999999997) (Int.negSucc 0) q85
                                                                                have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 24) (Int.ofNat 1)
                                                                                have q89 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q90 := Oom.fuse_both _ _ _ _ _ _ q89 q16 (Int.ofNat 23) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.L z) (Int.negSucc 23) (Int.ofNat 1) rfl
                                                                                have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 8) (Int.negSucc 2999999999999999999999999999999999999999999997)
                                                                                  (Int.negSucc 71999999999999999999999999999999999999999999943) rfl
                                                                                have q97 := fun (q39 : Oom.Miss false q20 → Oom.Miss true q41 → Oom.Miss true q22 → False)
                                                                                  (q42 : Oom.Miss false q43 → Oom.Miss false q20 → Oom.Miss true q44 → Oom.Miss true q46 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 23) (Oom.L z) (Oom.dot (Int.ofNat 24) q16 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2)
                                                                                  (Oom.L z) q47)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 22) (Oom.L z) (Oom.dot (Int.ofNat 23) q16 Oom.dotZ))) → Oom.Miss true
                                                                                  (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 23) (Oom.L z) (Oom.dot (Int.ofNat 23) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False)
                                                                                  (q48 : Oom.Miss false q20) (q49 : Oom.Miss true q22) => have q69 := (Oom.weaken true true (Int.negSucc 17999999999999999999999999999999999999999999985)
                                                                                  (Int.negSucc 2999999999999999999999999999999999999999999997) q21 rfl q49 :); have q93 := (Oom.weaken true true
                                                                                  (Int.negSucc 71999999999999999999999999999999999999999999943) (Int.negSucc 2999999999999999999999999999999999999999999997) q21 rfl q49 :); have q95 := (fun
                                                                                  (q51 : Oom.Holds true q41) => have q57 := (Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51 :);
                                                                                  have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51 :);
                                                                                  have q70 := (Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ q69 q51 :); have q76 := (Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl true _ (Oom.miss_neg true
                                                                                  (Int.negSucc 0) rfl) q51 :); have q81 := (Oom.fuse_pos _ _ _ _ _ _ q80 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51 :);
                                                                                  have q87 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q51 :);
                                                                                  have q94 := (Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ q93 q51 :); (q42 q57 q48 q63 q70 q76 q81 q87 q94 :) :);
                                                                                  (Oom.pivot _ _ (fun (q50 : Oom.Miss true q41) => q39 q48 q50 q49) q95 :)
                                                                                let q99 := Oom.dot (Int.ofNat 1) (Oom.L m) q19
                                                                                let q100 := Oom.dot (Int.negSucc 1999999999999999999999999999999999999999999998) Oom.dotU q99
                                                                                have q108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 11999999999999999999999999999999999999999999995)
                                                                                have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q16 (Int.ofNat 6) (Int.negSucc 0) rfl
                                                                                have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.L m) (Int.negSucc 5) (Int.ofNat 1) rfl
                                                                                have q111 := @Eq.refl ℤ (Int.negSucc 11999999999999999999999999999999999999999999994)
                                                                                have q112 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999999999999999999999999999998) (Int.negSucc 0) q111
                                                                                have q114 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 5999999999999999999999999999999999999999999996)
                                                                                have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q16 (Int.ofNat 3) (Int.negSucc 0) rfl
                                                                                have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.L m) (Int.negSucc 2) (Int.ofNat 1) rfl
                                                                                have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 1) (Int.negSucc 1999999999999999999999999999999999999999999998) (Int.negSucc 0) rfl
                                                                                have q119 := Oom.fuse_both _ _ _ _ _ _ q64 q16 (Int.ofNat 5) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q120 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 (Oom.L m) (Int.negSucc 5) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q122 := @Eq.refl ℤ (Int.negSucc 11999999999999999999999999999999999999999999991)
                                                                                have q123 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 2) (Int.negSucc 1999999999999999999999999999999999999999999998)
                                                                                  (Int.negSucc 11999999999999999999999999999999999999999999991) q122
                                                                                have q127 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.L m) (Int.negSucc 5) (Int.ofNat 1) rfl
                                                                                have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 2) (Int.negSucc 1999999999999999999999999999999999999999999998)
                                                                                  (Int.negSucc 11999999999999999999999999999999999999999999991) rfl
                                                                                have q131 := fun (q98 : Oom.Miss false q20 → Oom.Miss true q100 → Oom.Miss true q41 → Oom.Miss true q22 → False) (q101 : Oom.Miss false (Oom.dot
                                                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L m) (Oom.dot (Int.ofNat 6) q16 Oom.dotZ))) → Oom.Miss false q20 → Oom.Miss true (Oom.dot
                                                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L m) q47)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L m) (Oom.dot
                                                                                  (Int.ofNat 1) (Oom.L z) (Oom.dot (Int.ofNat 5) q16 Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5)
                                                                                  (Oom.L m) q45)) → False) (q102 : Oom.Miss false q20) (q103 : Oom.Miss true q41) (q104 : Oom.Miss true q22) => have q106 := (fun (q105 : Oom.Miss true q100) =>
                                                                                  q98 q102 q105 q103 q104 :); have q124 := (Oom.weaken true true (Int.negSucc 11999999999999999999999999999999999999999999991)
                                                                                  (Int.negSucc 2999999999999999999999999999999999999999999997) q40 rfl q103 :); have q126 := (Oom.weaken true true
                                                                                  (Int.negSucc 11999999999999999999999999999999999999999999991) (Int.negSucc 2999999999999999999999999999999999999999999997) q21 rfl q104 :); have q130 := (fun
                                                                                  (q107 : Oom.Holds true q100) => have q113 := (Oom.fuse_pos _ _ _ _ _ _ q112 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107 :);
                                                                                  have q118 := (Oom.fuse_pos _ _ _ _ _ _ q117 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107 :);
                                                                                  have q125 := (Oom.fuse_pos _ _ _ _ _ _ q123 rfl rfl rfl true _ q124 q107 :); have q129 := (Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true)
                                                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q126 q107 :); (q101 q113 q102 q118 q125 q129 :) :); (Oom.pivot _ _ q106 q130 :)
                                                                                let q133 := Oom.V c.R0
                                                                                let q134 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q133 Oom.dotZ)
                                                                                have q142 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000000000) (Int.ofNat 3000000000000000000000000000000000000000000001)
                                                                                have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q133 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                                                                have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                                                have q146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000) (Int.ofNat 1)
                                                                                have q147 := Oom.fuse_left _ _ _ _ _ _ q146 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q148 := Oom.fuse_left _ _ _ _ _ _ q147 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q133 (Int.negSucc 1999999999) (Int.ofNat 1) rfl
                                                                                have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 1999999999999999999999999999999999999999999998) rfl
                                                                                have q152 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000000000) (Int.ofNat 1)
                                                                                have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q154 := Oom.fuse_left _ _ _ _ _ _ q153 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q133 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                                                                have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 2999999999999999999999999999999999999999999997) rfl
                                                                                have q158 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q159 := Oom.fuse_left _ _ _ _ _ _ q158 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q133 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                                                                have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 2999999999999999999999999999999999999999999997) rfl
                                                                                have q165 := fun (q132 : Oom.Miss false q134 → False) (q135 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 2999999999) q133 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 1999999999) q133 q99)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q40)) → Oom.Miss true (Oom.dot
                                                                                  (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q21)) → False) (q136 : Oom.Miss false q20) (q137 : Oom.Miss true q100)
                                                                                  (q138 : Oom.Miss true q41) (q139 : Oom.Miss true q22) => have q163 := (fun (q141 : Oom.Holds false q134) =>
                                                                                  have q145 := (Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q141 :);
                                                                                  have q151 := (Oom.fuse_pos _ _ _ _ _ _ q150 rfl rfl rfl true _ q137 q141 :); have q157 := (Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl true _ q138 q141 :);
                                                                                  have q162 := (Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ q139 q141 :); (q135 q145 q136 q151 q157 q162 :) :);
                                                                                  (Oom.pivot _ _ (fun (q140 : Oom.Miss false q134) => q132 q140) q163 :)
                                                                                let q167 := Oom.V (shield 1000000000000000000 * c.M)
                                                                                have q169 := fun (q166 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q133 (Oom.dot (Int.negSucc 0) q167 Oom.dotZ)))) =>
                                                                                  Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q167 q133 _ _ rfl) q166)
                                                                                have q170 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                have q171 := Oom.fuse_left _ _ _ _ _ _ q170 q167 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q133 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q173 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                                have q174 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.ofNat 1000000000000000000000000000000000000) q173
                                                                                have q175 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                                have q176 := Oom.fuse_left _ _ _ _ _ _ q175 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                                have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q167 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q173
                                                                                have q179 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                                have q183 := fun (q181 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                  (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q181)
                                                                                have q184 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                                have q185 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                                  (And.right q184)
                                                                                have q186 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                                have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q185
                                                                                have q189 := Oom.fuse_left _ _ _ _ _ _ q170 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                                  (Int.ofNat 1000000000000000000))
                                                                                have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q188
                                                                                have q193 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q183 q192)
                                                                                have q194 := Oom.fuse_pos _ _ _ _ _ _ q180 rfl rfl rfl true _ Oom.miss_zero q193
                                                                                have q195 := Oom.fuse_neg _ _ _ _ _ _ q178 rfl rfl rfl false false q194
                                                                                have q196 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q167 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                  (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q195
                                                                                have q197 := Oom.fuse_cancel _ _ _ _ _ _ q8 q167 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.ofNat 0) rfl
                                                                                have q199 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q196)
                                                                                have q200 := Oom.fuse_neg _ _ _ _ _ _ q174 rfl rfl rfl false false q199
                                                                                let q202 := Oom.L (H1 c)
                                                                                let q203 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q202 (Oom.dot (Int.negSucc 2999999999) q133 Oom.dotZ))
                                                                                have q212 := Oom.fuse_right _ _ _ _ _ _ q8 q133 (Int.negSucc 2999999999) (Int.negSucc 2999999999) rfl
                                                                                have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q216 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q217 := Oom.fuse_left _ _ _ _ _ _ q216 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q218 := Oom.fuse_both _ _ _ _ _ _ q217 q133 (Int.ofNat 1000000000) (Int.negSucc 2999999999) (Int.negSucc 1999999999) rfl
                                                                                have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                                                have q222 := Oom.fuse_left _ _ _ _ _ _ q216 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q223 := Oom.fuse_right _ _ _ _ _ _ q222 q133 (Int.negSucc 2999999999) (Int.negSucc 2999999999) rfl
                                                                                have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                                have q227 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q228 := Oom.fuse_left _ _ _ _ _ _ q227 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q229 := Oom.fuse_right _ _ _ _ _ _ q228 q133 (Int.negSucc 2999999999) (Int.negSucc 2999999999) rfl
                                                                                have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                                                                have q235 := fun (q201 : Oom.Miss false q203 → False) (q204 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 0) q202 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202 (Oom.dot
                                                                                  (Int.ofNat 1000000000) q133 q99))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q40)) → Oom.Miss true (Oom.dot
                                                                                  (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q21)) → False) (q205 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 2999999999) q133 Oom.dotZ))) (q206 : Oom.Miss false q20) (q207 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 1999999999) q133 q99))) (q208 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q40))) (q209 : Oom.Miss true
                                                                                  (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q21))) => have q233 := (fun (q211 : Oom.Holds false q203) =>
                                                                                  have q215 := (Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q205 q211 :);
                                                                                  have q221 := (Oom.fuse_pos _ _ _ _ _ _ q220 rfl rfl rfl true _ q207 q211 :); have q226 := (Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ q208 q211 :);
                                                                                  have q232 := (Oom.fuse_pos _ _ _ _ _ _ q231 rfl rfl rfl true _ q209 q211 :); (q204 q215 q206 q221 q226 q232 :) :);
                                                                                  (Oom.pivot _ _ (fun (q210 : Oom.Miss false q203) => q201 q210) q233 :)
                                                                                let q237 := Oom.L (c.r0 ^ shield 3000000000)
                                                                                have q238 := Oom.eq_le _ (H1 c) (@Eq.refl ℕ (c.r0 ^ shield 3000000000))
                                                                                have q240 := fun (q236 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q202 (Oom.dot (Int.negSucc 0) q237 Oom.dotZ)))) =>
                                                                                  Oom.Laws.L_leRow _ _ q238 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q237 q202 _ _ rfl) q236)
                                                                                have q241 := Oom.fuse_right _ _ _ _ _ _ q170 q133 (Int.negSucc 2999999999) (Int.ofNat 3000000000) rfl
                                                                                have q242 := Oom.fuse_left _ _ _ _ _ _ q241 q237 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q245 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 3000000000)) _ (shield_eq 3000000000) (@Eq.refl Bool true)
                                                                                have q246 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3000000000)
                                                                                have q247 := Oom.fuse_right _ _ _ _ _ _ q246 q133 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                                                                let q248 := Oom.L c.r0
                                                                                have q249 := Oom.fuse_left _ _ _ _ _ _ q247 q248 (Int.negSucc 2999999999) (Int.negSucc 0) rfl
                                                                                have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q237 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                let q253 := Oom.L (2 ^ c.R0)
                                                                                have q255 := fun (q252 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot (Int.negSucc 0) q253 Oom.dotZ)))) =>
                                                                                  Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q253 q248 _ _ rfl) q252)
                                                                                have q256 := Oom.fuse_right _ _ _ _ _ _ q170 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q257 := Oom.fuse_left _ _ _ _ _ _ q256 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q260 := Oom.fuse_cancel _ _ _ _ _ _ q8 q133 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q263 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q253 (Oom.dot (Int.negSucc 0) q133 Oom.dotZ)))
                                                                                  (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                                                                                have q264 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
                                                                                have q265 := Oom.fuse_neg _ _ _ _ _ _ q259 rfl rfl rfl false false q264
                                                                                have q266 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q255 q265)
                                                                                have q267 := Oom.fuse_cancel _ _ _ _ _ _ q260 q248 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q266
                                                                                have q270 := Oom.fuse_neg _ _ _ _ _ _ q251 rfl rfl rfl false false q269
                                                                                have q271 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q237 (Oom.dot
                                                                                  (Int.negSucc 2999999999) q248 Oom.dotZ)))) _ q245 q270
                                                                                have q272 := Oom.fuse_cancel _ _ _ _ _ _ q8 q133 (Int.ofNat 3000000000) (Int.negSucc 2999999999) rfl
                                                                                have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q237 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q271)
                                                                                have q276 := Oom.fuse_neg _ _ _ _ _ _ q244 rfl rfl rfl false false q275
                                                                                let q278 := Oom.L (H1 c * q2)
                                                                                let q279 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q278 (Oom.dot (Int.negSucc 0) q202 q19))
                                                                                let q281 := Oom.dot (Int.ofNat 1000000000) q133 (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ)
                                                                                let q282 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q278 q281)
                                                                                have q291 := Oom.fuse_right _ _ _ _ _ _ q8 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q292 := Oom.fuse_left _ _ _ _ _ _ q291 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q293 := Oom.fuse_left _ _ _ _ _ _ q292 q133 (Int.ofNat 1000000000) (Int.ofNat 1000000000) rfl
                                                                                have q294 := Oom.fuse_right _ _ _ _ _ _ q293 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                                                have q298 := Oom.fuse_left _ _ _ _ _ _ q291 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q299 := Oom.fuse_right _ _ _ _ _ _ q298 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                                have q303 := Oom.fuse_right _ _ _ _ _ _ q227 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q304 := Oom.fuse_right _ _ _ _ _ _ q303 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                                have q309 := fun (q277 : Oom.Miss false q279 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 0) q202 Oom.dotZ)) → Oom.Miss false q20 → False) (q280 : Oom.Miss true q282 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 0) q278 (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q278 (Oom.dot
                                                                                  (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q283 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q202 Oom.dotZ)))
                                                                                  (q284 : Oom.Miss false q20) (q285 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202 (Oom.dot (Int.ofNat 1000000000) q133 q99))))
                                                                                  (q286 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q40))) (q287 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 0) q202 q21))) => have q289 := (fun (q288 : Oom.Miss false q279) => q277 q288 q283 q284 :); have q308 := (fun (q290 : Oom.Holds false q279) =>
                                                                                  have q297 := (Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl true _ q285 q290 :); have q302 := (Oom.fuse_pos _ _ _ _ _ _ q301 rfl rfl rfl true _ q286 q290 :);
                                                                                  have q307 := (Oom.fuse_pos _ _ _ _ _ _ q306 rfl rfl rfl true _ q287 q290 :); (q280 q297 q302 q307 :) :); (Oom.pivot _ _ q289 q308 :)
                                                                                have q310 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (H1 c * q2))
                                                                                let q312 := Oom.dot (Int.negSucc 0) q278 Oom.dotZ
                                                                                let q313 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (z + 1)) q312)
                                                                                have q321 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q322 := Oom.fuse_right _ _ _ _ _ _ q321 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                                have q326 := Oom.fuse_right _ _ _ _ _ _ q227 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                                                have q331 := fun (q311 : Oom.Miss true q313 → Oom.Miss true q282 → False) (q314 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                  (z + 1)) (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1)) (Oom.dot
                                                                                  (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q315 : Oom.Miss true q282) (q316 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q278
                                                                                  (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ)))) (q317 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q278 (Oom.dot (Int.ofNat 1)
                                                                                  (Oom.L 1) Oom.dotZ)))) => have q319 := (fun (q318 : Oom.Miss true q313) => q311 q318 q315 :); have q330 := (fun (q320 : Oom.Holds true q313) =>
                                                                                  have q325 := (Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl false _ q316 q320 :); have q329 := (Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true)
                                                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q317 q320 :); (q314 q325 q329 :) :); (Oom.pivot _ _ q319 q330 :)
                                                                                let q333 := Oom.L (L1 c * m)
                                                                                let q334 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q333 q281)
                                                                                have q340 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q341 := Oom.fuse_right _ _ _ _ _ _ q340 q133 (Int.ofNat 1000000000) (Int.ofNat 1000000000) rfl
                                                                                have q342 := Oom.fuse_left _ _ _ _ _ _ q341 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q333 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                                                have q348 := fun (q332 : Oom.Miss false q334 → False) (q335 : Oom.Miss true q313 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                  (Int.ofNat 1) q333 q312)) → False) (q336 : Oom.Miss true q313) (q337 : Oom.Miss true q282) => have q346 := (fun (q339 : Oom.Holds false q334) =>
                                                                                  have q345 := (Oom.fuse_pos _ _ _ _ _ _ q344 rfl rfl rfl true _ q337 q339 :); (q335 q336 q345 :) :);
                                                                                  (Oom.pivot _ _ (fun (q338 : Oom.Miss false q334) => q332 q338) q346 :)
                                                                                have q349 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (L1 c * m))
                                                                                have q350 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q351 := Oom.fuse_right _ _ _ _ _ _ q350 q133 (Int.ofNat 1000000000) (Int.negSucc 999999999) rfl
                                                                                have q352 := Oom.fuse_left _ _ _ _ _ _ q351 (Oom.L (L1 c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q355 := Oom.eq_le (L1 c) _ (@Eq.refl ℕ (c.r0 ^ shield 1000000000))
                                                                                have q356 := Oom.fuse_right _ _ _ _ _ _ q170 q133 (Int.ofNat 1000000000) (Int.negSucc 999999999) rfl
                                                                                let q357 := Oom.L (c.r0 ^ shield 1000000000)
                                                                                have q358 := Oom.fuse_left _ _ _ _ _ _ q356 q357 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 (Oom.L (L1 c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q361 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000000000)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                                                                have q362 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                                                                have q363 := Oom.fuse_right _ _ _ _ _ _ q362 q133 (Int.ofNat 1000000000) (Int.negSucc 0) rfl
                                                                                have q364 := Oom.fuse_left _ _ _ _ _ _ q363 q248 (Int.ofNat 1000000000) (Int.ofNat 1) rfl
                                                                                have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 q357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q367 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                                                                have q368 := Oom.fuse_right _ _ _ _ _ _ q170 q133 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q369 := Oom.fuse_left _ _ _ _ _ _ q368 q253 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q248 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q372 := Oom.fuse_cancel _ _ _ _ _ _ q8 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q253 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q375 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q253 (Oom.dot (Int.ofNat 1) q133 Oom.dotZ)))
                                                                                  (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                                                                                have q376 := Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q375
                                                                                have q377 := Oom.fuse_neg _ _ _ _ _ _ q371 rfl rfl rfl false false q376
                                                                                have q378 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q248 (Oom.dot
                                                                                  (Int.ofNat 1) q253 Oom.dotZ)))) _ q367 q377
                                                                                have q379 := Oom.fuse_cancel _ _ _ _ _ _ q372 q248 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q381 := Oom.fuse_pos _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q378)
                                                                                have q382 := Oom.fuse_neg _ _ _ _ _ _ q366 rfl rfl rfl false false q381
                                                                                have q383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000) (Int.ofNat 1000000000000000000000000000000000000000000001)
                                                                                have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q133 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                                                                have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                                                have q386 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q169 q200)
                                                                                have q387 := Oom.fuse_pos _ _ _ _ _ _ q385 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q386
                                                                                have q388 := Oom.fuse_cancel _ _ _ _ _ _ q356 q357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q390 := Oom.fuse_neg _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q387
                                                                                have q391 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q357 (Oom.dot
                                                                                  (Int.ofNat 1000000000) q248 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q357 Oom.dotZ))) _ q361 q382 q390
                                                                                have q392 := Oom.fuse_cancel _ _ _ _ _ _ q8 q133 (Int.negSucc 999999999) (Int.ofNat 1000000000) rfl
                                                                                have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q357 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q395 := Oom.fuse_pos _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q391)
                                                                                have q396 := Oom.fuse_neg _ _ _ _ _ _ q360 rfl rfl rfl false false q395
                                                                                have q397 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (L1 c)) (Oom.dot
                                                                                  (Int.ofNat 1) q357 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q355) q396
                                                                                have q398 := Oom.fuse_cancel _ _ _ _ _ _ q392 (Oom.L (L1 c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q397)
                                                                                have q401 := Oom.fuse_neg _ _ _ _ _ _ q354 rfl rfl rfl false false q400
                                                                                have q402 := Oom.fuse_right _ _ _ _ _ _ q170 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q403 := Oom.fuse_right _ _ _ _ _ _ q402 q133 (Int.ofNat 1000000000) (Int.negSucc 999999999) rfl
                                                                                have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000) (Int.ofNat 1)
                                                                                have q407 := Oom.fuse_left _ _ _ _ _ _ q406 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q133 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                                                                have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 1000000000000000000000000000000000000000000000) rfl
                                                                                have q410 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000)
                                                                                have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q413 := Oom.fuse_pos _ _ _ _ _ _ q412 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base m))
                                                                                have q414 := Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl true _ q413 q386
                                                                                have q415 := Oom.fuse_neg _ _ _ _ _ _ q405 rfl rfl rfl false false q414
                                                                                have q416 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q333 (Oom.dot (Int.ofNat 1) (Oom.L (L1 c)) (Oom.dot
                                                                                  (Int.ofNat 1) (Oom.L m) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q333 Oom.dotZ))) _ (And.left q349) q401 q415
                                                                                let q418 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (z + 1 + L1 c * m)) q312)
                                                                                have q424 := Oom.fuse_right _ _ _ _ _ _ q8 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q425 := Oom.fuse_left _ _ _ _ _ _ q424 (Oom.L (z + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 (Oom.L (z + 1 + L1 c * m)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                have q429 := Oom.fuse_left _ _ _ _ _ _ q424 q333 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 (Oom.L (z + 1 + L1 c * m)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                have q435 := fun (q417 : Oom.Miss true q418 → False) (q419 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1 + L1 c * m))
                                                                                  (Oom.dot (Int.ofNat 1) (Oom.L (z + 1)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1 + L1 c * m))
                                                                                  (Oom.dot (Int.ofNat 1) q333 Oom.dotZ))) → False) (q420 : Oom.Miss true q313) (q421 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                  (Int.ofNat 1) q333 q312))) => have q433 := (fun (q423 : Oom.Holds true q418) => have q428 := (Oom.fuse_pos _ _ _ _ _ _ q427 rfl rfl rfl false _ q420 q423 :);
                                                                                  have q432 := (Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q421 q423 :); (q419 q428 q432 :) :);
                                                                                  (Oom.pivot _ _ (fun (q422 : Oom.Miss true q418) => q417 q422) q433 :)
                                                                                have q439 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (z + 1 + L1 c * m))
                                                                                have q441 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (z + 1)))
                                                                                let q446 := Oom.dot (Int.ofNat 1) q16 Oom.dotZ
                                                                                let q447 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q133 (Oom.dot (Int.negSucc 0) (Oom.L m) q446))
                                                                                have q456 := Oom.fuse_nil (Int.ofNat 500000000) (Int.ofNat 3000000000) (Int.ofNat 500000000)
                                                                                have q457 := Oom.fuse_right _ _ _ _ _ _ q456 q16 (Int.ofNat 1) (Int.ofNat 6) rfl
                                                                                have q458 := Oom.fuse_right _ _ _ _ _ _ q457 (Oom.L m) (Int.negSucc 0) (Int.negSucc 5) rfl
                                                                                have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 q133 (Int.negSucc 2999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q462 := Oom.fuse_nil (Int.ofNat 500000000) (Int.ofNat 2000000000) (Int.ofNat 500000000)
                                                                                have q463 := Oom.fuse_both _ _ _ _ _ _ q462 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 3) rfl
                                                                                have q464 := Oom.fuse_both _ _ _ _ _ _ q463 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 2) rfl
                                                                                have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q133 (Int.negSucc 1999999999) (Int.ofNat 500000000) rfl
                                                                                have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                                                have q468 := Oom.fuse_both _ _ _ _ _ _ q456 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5) rfl
                                                                                have q469 := Oom.fuse_left _ _ _ _ _ _ q468 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q470 := Oom.fuse_right _ _ _ _ _ _ q469 (Oom.L m) (Int.negSucc 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 2999999999))
                                                                                have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q133 (Int.negSucc 2999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                                                                have q474 := Oom.fuse_left _ _ _ _ _ _ q456 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q475 := Oom.fuse_both _ _ _ _ _ _ q474 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5) rfl
                                                                                have q476 := Oom.fuse_right _ _ _ _ _ _ q475 (Oom.L m) (Int.negSucc 0) (Int.negSucc 5) rfl
                                                                                have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q133 (Int.negSucc 2999999999) (Int.ofNat 500000000) rfl
                                                                                have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                                                                have q482 := fun (q445 : Oom.Miss false q447 → False) (q448 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 2999999999) q133 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 1999999999) q133 q99)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q40)) → Oom.Miss true (Oom.dot
                                                                                  (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q21)) → False) (q449 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 5)
                                                                                  (Oom.L m) (Oom.dot (Int.ofNat 6) q16 Oom.dotZ)))) (q450 : Oom.Miss false q20) (q451 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2)
                                                                                  (Oom.L m) q47))) (q452 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L m) (Oom.dot (Int.ofNat 1) (Oom.L z) (Oom.dot
                                                                                  (Int.ofNat 5) q16 Oom.dotZ))))) (q453 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L m) q45))) => have q480 := (fun
                                                                                  (q455 : Oom.Holds false q447) => have q461 := (Oom.fuse_pos _ _ _ _ _ _ q460 rfl rfl rfl false _ q449 q455 :);
                                                                                  have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ q451 q455 :); have q473 := (Oom.fuse_pos _ _ _ _ _ _ q472 rfl rfl rfl true _ q452 q455 :);
                                                                                  have q479 := (Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl true _ q453 q455 :); (q448 q461 q450 q467 q473 q479 :) :);
                                                                                  (Oom.pivot _ _ (fun (q454 : Oom.Miss false q447) => q445 q454) q480 :)
                                                                                let q484 := Oom.L (z + m)
                                                                                let q485 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q484 (Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ))
                                                                                let q487 := Oom.dot (Int.ofNat 500000000) q133 q446
                                                                                have q491 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q492 := Oom.fuse_right _ _ _ _ _ _ q491 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q493 := Oom.fuse_left _ _ _ _ _ _ q492 q133 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                                                                have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q484 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q499 := fun (q483 : Oom.Miss false q485 → False) (q486 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q484 q487)) → False)
                                                                                  (q488 : Oom.Miss false q447) => have q497 := (fun (q490 : Oom.Holds false q485) =>
                                                                                  have q496 := (Oom.fuse_pos _ _ _ _ _ _ q495 rfl rfl rfl false _ q488 q490 :); (q486 q496 :) :);
                                                                                  (Oom.pivot _ _ (fun (q489 : Oom.Miss false q485) => q483 q489) q497 :)
                                                                                have q500 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
                                                                                let q502 := Oom.L (c.r0 ^ shield 500000000 * q2)
                                                                                let q503 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 q487)
                                                                                have q508 := Oom.fuse_right _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q509 := Oom.fuse_right _ _ _ _ _ _ q508 q133 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                                                                have q510 := Oom.fuse_left _ _ _ _ _ _ q509 q484 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q502 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q516 := fun (q501 : Oom.Miss false q503 → False) (q504 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q502 (Oom.dot
                                                                                  (Int.negSucc 0) q484 Oom.dotZ))) → False) (q505 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q484 q487))) => have q514 := (fun
                                                                                  (q507 : Oom.Holds false q503) => have q513 := (Oom.fuse_pos _ _ _ _ _ _ q512 rfl rfl rfl false _ q505 q507 :); (q504 q513 :) :);
                                                                                  (Oom.pivot _ _ (fun (q506 : Oom.Miss false q503) => q501 q506) q514 :)
                                                                                have q517 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000 * q2))
                                                                                have q518 := Oom.fuse_cancel _ _ _ _ _ _ q170 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q519 := Oom.fuse_right _ _ _ _ _ _ q518 q133 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                                                                let q520 := Oom.L (c.r0 ^ shield 500000000)
                                                                                have q521 := Oom.fuse_left _ _ _ _ _ _ q519 q520 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q522 := Oom.fuse_cancel _ _ _ _ _ _ q521 q502 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q524 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000)) _ (shield_eq 500000000) (@Eq.refl Bool true)
                                                                                have q525 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500000000)
                                                                                have q526 := Oom.fuse_right _ _ _ _ _ _ q525 q133 (Int.ofNat 500000000) (Int.negSucc 0) rfl
                                                                                have q527 := Oom.fuse_left _ _ _ _ _ _ q526 q248 (Int.ofNat 500000000) (Int.ofNat 1) rfl
                                                                                have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q520 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q530 := Oom.fuse_neg _ _ _ _ _ _ q529 rfl rfl rfl false false q381
                                                                                have q531 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 500000000000000000000000000000000000000000001)
                                                                                have q532 := Oom.fuse_cancel _ _ _ _ _ _ q531 q133 (Int.negSucc 499999999) (Int.ofNat 1) rfl
                                                                                have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                                                have q534 := Oom.fuse_pos _ _ _ _ _ _ q533 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q386
                                                                                have q535 := Oom.fuse_right _ _ _ _ _ _ q170 q133 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                                                                have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q520 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                have q538 := Oom.fuse_neg _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q534
                                                                                have q539 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q520 (Oom.dot (Int.ofNat 500000000) q248 Oom.dotZ))))
                                                                                  (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q520 Oom.dotZ))) _ q524 q530 q538
                                                                                have q540 := Oom.fuse_cancel _ _ _ _ _ _ q8 q133 (Int.negSucc 499999999) (Int.ofNat 500000000) rfl
                                                                                have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 q520 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q539)
                                                                                have q544 := Oom.fuse_neg _ _ _ _ _ _ q523 rfl rfl rfl false false q543
                                                                                have q545 := Oom.fuse_right _ _ _ _ _ _ q170 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q546 := Oom.fuse_right _ _ _ _ _ _ q545 q133 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                                                                have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 q502 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                have q549 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 1)
                                                                                have q550 := Oom.fuse_left _ _ _ _ _ _ q549 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q551 := Oom.fuse_cancel _ _ _ _ _ _ q550 q133 (Int.negSucc 499999999) (Int.ofNat 1) rfl
                                                                                have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                                  (Int.negSucc 500000000000000000000000000000000000000000000) rfl
                                                                                have q553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000)
                                                                                have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q556 := Oom.fuse_pos _ _ _ _ _ _ q555 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base b))
                                                                                have q557 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                                                                have q558 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) q557
                                                                                have q559 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 0)
                                                                                  (Int.negSucc 500000000000000000000000000000000000000000000) rfl
                                                                                have q562 := Oom.fuse_pos _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q556 q558
                                                                                have q563 := Oom.fuse_pos _ _ _ _ _ _ q552 rfl rfl rfl true _ q562 q386
                                                                                have q564 := Oom.fuse_neg _ _ _ _ _ _ q548 rfl rfl rfl false false q563
                                                                                have q565 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 (Oom.dot (Int.ofNat 1) q520 q446))))
                                                                                  (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 Oom.dotZ))) _ (And.left q517) q544 q564
                                                                                have q568 := fun (q566 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q502 (Oom.dot (Int.negSucc 0) q484 Oom.dotZ)))) =>
                                                                                  Oom.Laws.L_leRow _ _ le (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q484 q502 _ _ rfl) q566)
                                                                                have q569 := Oom.combine _ _ _ q499 q500 (Oom.combine _ _ _ q516 q565 q568)
                                                                                let q572 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) (Oom.dot (Int.negSucc 3) (Oom.L z) q47))
                                                                                have q585 := Oom.fuse_both _ _ _ _ _ _ q64 q16 (Int.ofNat 6) (Int.ofNat 3) (Int.ofNat 24) rfl
                                                                                have q586 := Oom.fuse_right _ _ _ _ _ _ q585 (Oom.L z) (Int.negSucc 3) (Int.negSucc 23) rfl
                                                                                have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 (Oom.L m) (Int.negSucc 5) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                                                have q590 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4)
                                                                                have q591 := Oom.fuse_both _ _ _ _ _ _ q590 q16 (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 3) rfl
                                                                                have q592 := Oom.fuse_right _ _ _ _ _ _ q591 (Oom.L z) (Int.negSucc 3) (Int.negSucc 2) rfl
                                                                                have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 (Oom.L m) (Int.negSucc 2) (Int.ofNat 1) rfl
                                                                                have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q596 := Oom.fuse_both _ _ _ _ _ _ q64 q16 (Int.ofNat 5) (Int.ofNat 3) (Int.ofNat 23) rfl
                                                                                have q597 := Oom.fuse_both _ _ _ _ _ _ q596 (Oom.L z) (Int.ofNat 1) (Int.negSucc 3) (Int.negSucc 22) rfl
                                                                                have q598 := Oom.fuse_cancel _ _ _ _ _ _ q597 (Oom.L m) (Int.negSucc 5) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q599 := Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                                                have q601 := Oom.fuse_both _ _ _ _ _ _ q65 q16 (Int.ofNat 5) (Int.ofNat 3) (Int.ofNat 23) rfl
                                                                                have q602 := Oom.fuse_right _ _ _ _ _ _ q601 (Oom.L z) (Int.negSucc 3) (Int.negSucc 23) rfl
                                                                                have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 (Oom.L m) (Int.negSucc 5) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                                                have q607 := fun (q571 : Oom.Miss false q43 → Oom.Miss false q20 → Oom.Miss true q572 → Oom.Miss true q44 → Oom.Miss true q46 → False) (q573 : Oom.Miss false
                                                                                  (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L m) (Oom.dot (Int.ofNat 6) q16 Oom.dotZ))) → Oom.Miss false q20 → Oom.Miss true (Oom.dot
                                                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L m) q47)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5) (Oom.L m) (Oom.dot
                                                                                  (Int.ofNat 1) (Oom.L z) (Oom.dot (Int.ofNat 5) q16 Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5)
                                                                                  (Oom.L m) q45)) → False) (q574 : Oom.Miss false q43) (q575 : Oom.Miss false q20) (q576 : Oom.Miss true q44) (q577 : Oom.Miss true q46) (q578 : Oom.Miss true
                                                                                  (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 23) (Oom.L z) (Oom.dot (Int.ofNat 24) q16 Oom.dotZ)))) (q579 : Oom.Miss true (Oom.dot
                                                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L z) q47))) (q580 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 22) (Oom.L z)
                                                                                  (Oom.dot (Int.ofNat 23) q16 Oom.dotZ)))) (q581 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 23) (Oom.L z) (Oom.dot (Int.ofNat 23) q16
                                                                                  (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) => have q583 := (fun (q582 : Oom.Miss true q572) => q571 q574 q575 q582 q576 q577 :); have q606 := (fun
                                                                                  (q584 : Oom.Holds true q572) => have q589 := (Oom.fuse_pos _ _ _ _ _ _ q588 rfl rfl rfl false _ q578 q584 :);
                                                                                  have q595 := (Oom.fuse_pos _ _ _ _ _ _ q594 rfl rfl rfl true _ q579 q584 :); have q600 := (Oom.fuse_pos _ _ _ _ _ _ q599 rfl rfl rfl true _ q580 q584 :);
                                                                                  have q605 := (Oom.fuse_pos _ _ _ _ _ _ q604 rfl rfl rfl true _ q581 q584 :); (q573 q589 q575 q595 q600 q605 :) :); (Oom.pivot _ _ q583 q606 :)
                                                                                let q609 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q133 (Oom.dot (Int.negSucc 0) (Oom.L z) q446))
                                                                                have q618 := Oom.fuse_right _ _ _ _ _ _ q457 (Oom.L z) (Int.negSucc 0) (Int.negSucc 5) rfl
                                                                                have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q133 (Int.negSucc 2999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 499999999))
                                                                                have q622 := Oom.fuse_right _ _ _ _ _ _ q463 (Oom.L z) (Int.negSucc 0) (Int.negSucc 3) rfl
                                                                                have q623 := Oom.fuse_left _ _ _ _ _ _ q622 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q133 (Int.negSucc 1999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 500000000))
                                                                                have q627 := Oom.fuse_both _ _ _ _ _ _ q468 (Oom.L z) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 4) rfl
                                                                                have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q133 (Int.negSucc 2999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                                                                have q631 := Oom.fuse_right _ _ _ _ _ _ q475 (Oom.L z) (Int.negSucc 0) (Int.negSucc 5) rfl
                                                                                have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q133 (Int.negSucc 2999999999) (Int.ofNat 500000000) rfl
                                                                                have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                                                                have q637 := fun (q608 : Oom.Miss false q609 → False) (q610 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 2999999999) q133 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 1999999999) q133 q99)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q40)) → Oom.Miss true (Oom.dot
                                                                                  (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q133 q21)) → False) (q611 : Oom.Miss false q43) (q612 : Oom.Miss false q20)
                                                                                  (q613 : Oom.Miss true q572) (q614 : Oom.Miss true q44) (q615 : Oom.Miss true q46) => have q635 := (fun (q617 : Oom.Holds false q609) =>
                                                                                  have q621 := (Oom.fuse_pos _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q611 q617 :);
                                                                                  have q626 := (Oom.fuse_pos _ _ _ _ _ _ q625 rfl rfl rfl true _ q613 q617 :); have q630 := (Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true)
                                                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q614 q617 :); have q634 := (Oom.fuse_pos _ _ _ _ _ _ q633 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                  (@Eq.refl Bool true) true _ q615 q617 :); (q610 q621 q612 q626 q630 q634 :) :); (Oom.pivot _ _ (fun (q616 : Oom.Miss false q609) => q608 q616) q635 :)
                                                                                let q639 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q484 (Oom.dot (Int.negSucc 0) (Oom.L z) Oom.dotZ))
                                                                                have q644 := Oom.fuse_right _ _ _ _ _ _ q491 (Oom.L z) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q645 := Oom.fuse_left _ _ _ _ _ _ q644 q133 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                                                                have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q484 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q651 := fun (q638 : Oom.Miss false q639 → False) (q640 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q484 q487)) → False)
                                                                                  (q641 : Oom.Miss false q609) => have q649 := (fun (q643 : Oom.Holds false q639) =>
                                                                                  have q648 := (Oom.fuse_pos _ _ _ _ _ _ q647 rfl rfl rfl false _ q641 q643 :); (q640 q648 :) :);
                                                                                  (Oom.pivot _ _ (fun (q642 : Oom.Miss false q639) => q638 q642) q649 :)
                                                                                have q652 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
                                                                                have q653 := Oom.combine _ _ _ q651 q652 (Oom.combine _ _ _ q516 q565 q568)
                                                                                have q656 := fun (q1 : Nat.lt (H1 c * q2) (z + 1 + L1 c * m)) => have q438 := (fun (q436 : Oom.Miss true q418) => And.left (@Oom.Laws.L_ltRow _ _ q1)
                                                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q278 _ _ q312 rfl) q436) :); have q440 := (Oom.combine _ _ _ q348 q416 (Oom.combine _ _ _ q435 q438
                                                                                  (And.left q439)) :); have q442 := (Oom.combine _ _ _ q309 q310 (Oom.combine _ _ _ q331 q440 q441) :); have q443 := (Oom.combine _ _ _ q235
                                                                                  (Oom.FM.Forward.lift1 _ _ q240 q276) q442 :); have q444 := (Oom.combine _ _ _ q165 (Oom.FM.Forward.lift1 _ _ q169 q200) q443 :);
                                                                                  have q570 := (Oom.combine _ _ _ q131 q444 (Oom.combine _ _ _ q482 q569 q443) :); have q654 := (Oom.combine _ _ _ q607 (Oom.combine _ _ _ q637 q653 q443)
                                                                                  (Oom.combine _ _ _ q482 q569 q443) :); have q655 := (Oom.combine _ _ _ q37 q38 (Oom.combine _ _ _ q97 q570 q654) :); (Oom.combine _ _ _ q13 q14 q655 :)
                                                                                exact Nat.le_of_not_gt q656))
  have h₁ := (h.second.filter (fun t => t false ≤ b ∧ t true ≤ b)).cut (z := z + 1) b
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := b + 1
         have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
         have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q13 := fun (q3 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
           (Oom.L 1) Oom.dotZ)) → False) => have q6 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q3 q5 :); have q12 := (fun (q7 : Oom.Holds false (Oom.dot
           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q11 := (Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q7 :); (q4 q11 :) :); (Oom.pivot _ _ q6 q12 :)
         have q14 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
         let q16 := Oom.L q2
         let q17 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
         let q19 := Oom.dot (Int.negSucc 0) q16 Oom.dotZ
         let q20 := Oom.dot (Int.negSucc 0) Oom.dotU q19
         let q21 := Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
         let q22 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) Oom.dotU q21
         have q26 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999999999998)
         have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q33 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997)
         have q34 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 0) q33
         have q38 := fun (q15 : Oom.Miss false q17 → False) (q18 : Oom.Miss false q20 → Oom.Miss true q22 → False) (q23 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q36 := (fun
           (q25 : Oom.Holds false q17) => have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q23 q25 :); have q35 := (Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _
           (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); (q18 q29 q35 :) :); (Oom.pivot _ _ (fun (q24 : Oom.Miss false q17) => q15 q24) q36 :)
         have q39 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
         let q41 := Oom.dot (Int.ofNat 1) (Oom.L z) q19
         let q42 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) Oom.dotU q41
         let q44 := Oom.dot (Int.ofNat 2000000000000000000) q16 Oom.dotZ
         let q45 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999) (Oom.L z) q44)
         let q46 := Oom.dot (Int.ofNat 1999999999999999999) q16 Oom.dotZ
         let q47 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999998) (Oom.L z) q46)
         let q48 := Oom.dot (Int.ofNat 1999999999999999999) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
         let q49 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999) (Oom.L z) q48)
         let q50 := Oom.dot (Int.ofNat 1999799999999999999) q16 Oom.dotZ
         have q55 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1999999999999999999999999999999999999999999999999999999999999996000000000000000001)
         have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q16 (Int.ofNat 2000000000000000000) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L z) (Int.negSucc 1999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q58 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999996000000000000000000)
         have q59 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q58
         have q61 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999) (Int.ofNat 1999999999999999998999999999999999999999999999999999999999999996000000000000000000)
         have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q16 (Int.ofNat 1999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L z) (Int.negSucc 1999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q64 := @Eq.refl ℤ (Int.negSucc 1999999999999999998999999999999999999999999999999999999999999995999999999999999999)
         have q65 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q64
         have q67 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1)
         have q68 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q69 := Oom.fuse_both _ _ _ _ _ _ q68 q16 (Int.ofNat 1999999999999999999) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L z) (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
         have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997)
           (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999995999999999999999997) rfl
         have q74 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3999600000000000000000000000000000000) (Int.ofNat 3999599999999999999999999999999999999999999999999999999999999992000799999999999998000000000000000001)
         have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q16 (Int.ofNat 3999600000000000000000000000000000000) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.L z) (Int.negSucc 3999599999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q77 := @Eq.refl ℤ (Int.negSucc 3999599999999999999999999999999999999999999999999999999999999992000799999999999998000000000000000000)
         have q78 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 1999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q77
         have q80 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999799999999999999) (Int.ofNat 1999799999999999998999999999999999999999999999999999999999999996000400000000000001)
         have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q16 (Int.ofNat 1999799999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.L z) (Int.negSucc 1999799999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q83 := @Eq.refl ℤ (Int.negSucc 1999799999999999998999999999999999999999999999999999999999999996000400000000000000)
         have q84 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q83
         have q86 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3999599999999999999999999999999999999) (Int.ofNat 3999599999999999999999999999999999998999999999999999999999999992000799999999999998000000000000000000)
         have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q16 (Int.ofNat 3999599999999999999999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.L z) (Int.negSucc 3999599999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q89 := @Eq.refl ℤ (Int.negSucc 3999599999999999999999999999999999998999999999999999999999999992000799999999999997999999999999999999)
         have q90 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 2000000000000000002) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q89
         have q92 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3999600000000000000000000000000000000) (Int.ofNat 1)
         have q93 := Oom.fuse_left _ _ _ _ _ _ q92 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q94 := Oom.fuse_both _ _ _ _ _ _ q93 q16 (Int.ofNat 3999599999999999999999999999999999999) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.L z) (Int.negSucc 3999599999999999999999999999999999999) (Int.ofNat 1) rfl
         have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 2000000000000000002) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997)
           (Int.negSucc 3999599999999999999999999999999999999999999999999999999999999992000799999999999997999999999999999997) rfl
         have q101 := fun (q40 : Oom.Miss false q20 → Oom.Miss true q42 → Oom.Miss true q22 → False) (q43 : Oom.Miss false q45 → Oom.Miss false q20 → Oom.Miss true q47 → Oom.Miss true q49 → Oom.Miss true (Oom.dot
           (Int.ofNat 1999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 3999599999999999999999999999999999999) (Oom.L z) (Oom.dot (Int.ofNat 3999600000000000000000000000000000000) q16 Oom.dotZ))) → Oom.Miss true (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1999799999999999998) (Oom.L z) q50)) → Oom.Miss true (Oom.dot (Int.ofNat 2000000000000000002) Oom.dotU (Oom.dot (Int.negSucc 3999599999999999999999999999999999998) (Oom.L z) (Oom.dot
           (Int.ofNat 3999599999999999999999999999999999999) q16 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 2000000000000000002) Oom.dotU (Oom.dot (Int.negSucc 3999599999999999999999999999999999999) (Oom.L z) (Oom.dot
           (Int.ofNat 3999599999999999999999999999999999999) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q51 : Oom.Miss false q20) (q52 : Oom.Miss true q22) => have q72 := (Oom.weaken true true
           (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999995999999999999999997) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) q21 rfl q52 :); have q97 := (Oom.weaken true true
           (Int.negSucc 3999599999999999999999999999999999999999999999999999999999999992000799999999999997999999999999999997) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) q21 rfl q52 :); have q99 := (fun
           (q54 : Oom.Holds true q42) => have q60 := (Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q54 :); have q66 := (Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl true _ (Oom.miss_neg true
           (Int.negSucc 0) rfl) q54 :); have q73 := (Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q72 q54 :); have q79 := (Oom.fuse_pos _ _ _ _ _ _ q78 rfl rfl rfl true _
           (Oom.miss_neg true (Int.negSucc 0) rfl) q54 :); have q85 := (Oom.fuse_pos _ _ _ _ _ _ q84 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q54 :); have q91 := (Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl true _
           (Oom.miss_neg true (Int.negSucc 0) rfl) q54 :); have q98 := (Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q97 q54 :); (q43 q60 q51 q66 q73 q79 q85 q91 q98 :) :);
           (Oom.pivot _ _ (fun (q53 : Oom.Miss true q42) => q40 q51 q53 q52) q99 :)
         let q103 := Oom.dot (Int.ofNat 1) (Oom.L m) q19
         let q104 := Oom.dot (Int.negSucc 999899999999999999999999999999999999999999999999999999999999998) Oom.dotU q103
         have q112 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1999799999999999999999999999999999999999999999999999999999999998000000000000000001)
         have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q16 (Int.ofNat 2000000000000000000) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L m) (Int.negSucc 1999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q115 := @Eq.refl ℤ (Int.negSucc 1999799999999999999999999999999999999999999999999999999999999998000000000000000000)
         have q116 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.negSucc 0) (Int.negSucc 999899999999999999999999999999999999999999999999999999999999998) (Int.negSucc 0) q115
         have q118 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999799999999999999) (Int.ofNat 1999600019999999999000099999999999999999999999999999999999999998000200000000000000)
         have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q16 (Int.ofNat 1999799999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.L m) (Int.negSucc 1999799999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q121 := @Eq.refl ℤ (Int.negSucc 1999600019999999999000099999999999999999999999999999999999999998000199999999999999)
         have q122 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 1) (Int.negSucc 999899999999999999999999999999999999999999999999999999999999998) (Int.negSucc 0) q121
         have q124 := Oom.fuse_both _ _ _ _ _ _ q67 q16 (Int.ofNat 1999999999999999999) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q125 := Oom.fuse_left _ _ _ _ _ _ q124 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 (Oom.L m) (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
         have q127 := @Eq.refl ℤ (Int.negSucc 1999799999999999999999999999999999999999999999999999999999999997999999999999999997)
         have q128 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 2) (Int.negSucc 999899999999999999999999999999999999999999999999999999999999998)
           (Int.negSucc 1999799999999999999999999999999999999999999999999999999999999997999999999999999997) q127
         have q131 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L m) (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
         have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 2) (Int.negSucc 999899999999999999999999999999999999999999999999999999999999998)
           (Int.negSucc 1999799999999999999999999999999999999999999999999999999999999997999999999999999997) rfl
         have q136 := fun (q102 : Oom.Miss false q20 → Oom.Miss true q104 → Oom.Miss true q42 → Oom.Miss true q22 → False) (q105 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999)
           (Oom.L m) q44)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1999799999999999998) (Oom.L m) q50)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.negSucc 1999999999999999999) (Oom.L m) (Oom.dot (Int.ofNat 1) (Oom.L z) q46))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999) (Oom.L m) q48)) → False) (q106 : Oom.Miss false q20)
           (q107 : Oom.Miss true q42) (q108 : Oom.Miss true q22) => have q110 := (fun (q109 : Oom.Miss true q104) => q102 q106 q109 q107 q108 :); have q129 := (Oom.weaken true true
           (Int.negSucc 1999799999999999999999999999999999999999999999999999999999999997999999999999999997) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) q41 rfl q107 :); have q133 := (Oom.weaken true true
           (Int.negSucc 1999799999999999999999999999999999999999999999999999999999999997999999999999999997) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) q21 rfl q108 :); have q135 := (fun
           (q111 : Oom.Holds true q104) => have q117 := (Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q111 :); have q123 := (Oom.fuse_pos _ _ _ _ _ _ q122 rfl rfl rfl true _ (Oom.miss_neg true
           (Int.negSucc 0) rfl) q111 :); have q130 := (Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q129 q111 :); have q134 := (Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true)
           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q133 q111 :); (q105 q117 q106 q123 q130 q134 :) :); (Oom.pivot _ _ q110 q135 :)
         let q138 := Oom.V c.R0
         let q139 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q138 Oom.dotZ)
         have q147 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000001)
         have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q149 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000)
         have q150 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q149
         have q152 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999900000000000000000000000) (Int.ofNat 1)
         have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q154 := Oom.fuse_left _ _ _ _ _ _ q153 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q138 (Int.negSucc 999899999999999999999999999) (Int.ofNat 1) rfl
         have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999899999999999999999999999999999999999999999999999999999999998) rfl
         have q158 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000) (Int.ofNat 1)
         have q159 := Oom.fuse_left _ _ _ _ _ _ q158 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q160 := Oom.fuse_left _ _ _ _ _ _ q159 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 1) rfl
         have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) rfl
         have q164 := Oom.fuse_left _ _ _ _ _ _ q158 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q165 := Oom.fuse_left _ _ _ _ _ _ q164 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 1) rfl
         have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999997) rfl
         have q171 := fun (q137 : Oom.Miss false q139 → False) (q140 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999899999999999999999999999) q138 q103)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q41)) → Oom.Miss true (Oom.dot
           (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q21)) → False) (q141 : Oom.Miss false q20) (q142 : Oom.Miss true q104) (q143 : Oom.Miss true q42) (q144 : Oom.Miss true q22) => have q169 := (fun
           (q146 : Oom.Holds false q139) => have q151 := (Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q146 :);
           have q157 := (Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl true _ q142 q146 :); have q163 := (Oom.fuse_pos _ _ _ _ _ _ q162 rfl rfl rfl true _ q143 q146 :);
           have q168 := (Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl true _ q144 q146 :); (q140 q151 q141 q157 q163 q168 :) :); (Oom.pivot _ _ (fun (q145 : Oom.Miss false q139) => q137 q145) q169 :)
         let q173 := Oom.V (shield 1000000000000000000 * c.M)
         have q175 := fun (q172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q138 (Oom.dot (Int.negSucc 0) q173 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
           (@Oom.Order.step _ _ q173 q138 _ _ rfl) q172)
         have q176 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
         have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q173 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q138 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q179 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
         have q180 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q179
         have q181 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
         have q182 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
         have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q179
         have q185 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
         have q189 := fun (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q187)
         have q190 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
         have q191 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q190)
         have q192 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
         have q194 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q191
         have q195 := Oom.fuse_left _ _ _ _ _ _ q176 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
         have q198 := Oom.fuse_neg _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q194
         have q199 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q189 q198)
         have q200 := Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl true _ Oom.miss_zero q199
         have q201 := Oom.fuse_neg _ _ _ _ _ _ q184 rfl rfl rfl false false q200
         have q202 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q173 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
           (@shield_eq _)) q201
         have q203 := Oom.fuse_cancel _ _ _ _ _ _ q8 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
         have q205 := Oom.fuse_pos _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q202)
         have q206 := Oom.fuse_neg _ _ _ _ _ _ q180 rfl rfl rfl false false q205
         let q208 := Oom.V c.R
         let q209 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q208 (Oom.dot (Int.negSucc 999999999999999999) q138 Oom.dotZ))
         have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000) (Int.ofNat 1)
         have q219 := Oom.fuse_right _ _ _ _ _ _ q218 q138 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999) rfl
         have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q208 (Int.negSucc 999999999) (Int.ofNat 1) rfl
         have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q223 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999900000) (Int.ofNat 1)
         have q224 := Oom.fuse_left _ _ _ _ _ _ q223 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q225 := Oom.fuse_left _ _ _ _ _ _ q224 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q226 := Oom.fuse_right _ _ _ _ _ _ q225 q138 (Int.negSucc 999999999999999999) (Int.negSucc 999899999999999999999999999) rfl
         have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q208 (Int.negSucc 999899999) (Int.ofNat 1) rfl
         have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
         have q230 := Oom.fuse_left _ _ _ _ _ _ q218 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q231 := Oom.fuse_left _ _ _ _ _ _ q230 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q232 := Oom.fuse_right _ _ _ _ _ _ q231 q138 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999) rfl
         have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q208 (Int.negSucc 999999999) (Int.ofNat 1) rfl
         have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
         have q236 := Oom.fuse_left _ _ _ _ _ _ q218 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q237 := Oom.fuse_left _ _ _ _ _ _ q236 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q238 := Oom.fuse_right _ _ _ _ _ _ q237 q138 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999) rfl
         have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q208 (Int.negSucc 999999999) (Int.ofNat 1) rfl
         have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
         have q244 := fun (q207 : Oom.Miss false q209 → False) (q210 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999) q208 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
           (Oom.dot (Int.negSucc 999899999) q208 q103)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q208 q41)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.negSucc 999999999) q208 q21)) → False) (q211 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 Oom.dotZ))) (q212 : Oom.Miss false q20) (q213 : Oom.Miss true (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999899999999999999999999999) q138 q103))) (q214 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q41))) (q215 : Oom.Miss true
           (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q21))) => have q242 := (fun (q217 : Oom.Holds false q209) => have q222 := (Oom.fuse_pos _ _ _ _ _ _ q221 rfl rfl rfl false _ q211 q217 :);
           have q229 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl true _ q213 q217 :); have q235 := (Oom.fuse_pos _ _ _ _ _ _ q234 rfl rfl rfl true _ q214 q217 :);
           have q241 := (Oom.fuse_pos _ _ _ _ _ _ q240 rfl rfl rfl true _ q215 q217 :); (q210 q222 q212 q229 q235 q241 :) :); (Oom.pivot _ _ (fun (q216 : Oom.Miss false q209) => q207 q216) q242 :)
         have q247 := fun (q245 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q208 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q208 _ _ rfl) q245)
         have q248 := Oom.fuse_right _ _ _ _ _ _ q176 q138 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
         have q249 := Oom.fuse_left _ _ _ _ _ _ q248 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q208 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q252 := Oom.fuse_cancel _ _ _ _ _ _ q8 q138 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
         have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q255 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q138 Oom.dotZ)))
           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
         have q256 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
         have q257 := Oom.fuse_neg _ _ _ _ _ _ q251 rfl rfl rfl false false q256
         let q259 := Oom.L (L2 c)
         let q260 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q259 (Oom.dot (Int.negSucc 999999999) q208 Oom.dotZ))
         have q269 := Oom.fuse_right _ _ _ _ _ _ q8 q208 (Int.negSucc 999999999) (Int.negSucc 999999999) rfl
         have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q273 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q274 := Oom.fuse_left _ _ _ _ _ _ q273 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q275 := Oom.fuse_both _ _ _ _ _ _ q274 q208 (Int.ofNat 100000) (Int.negSucc 999999999) (Int.negSucc 999899999) rfl
         have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
         have q279 := Oom.fuse_left _ _ _ _ _ _ q273 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q280 := Oom.fuse_right _ _ _ _ _ _ q279 q208 (Int.negSucc 999999999) (Int.negSucc 999999999) rfl
         have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q284 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q285 := Oom.fuse_left _ _ _ _ _ _ q284 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q286 := Oom.fuse_right _ _ _ _ _ _ q285 q208 (Int.negSucc 999999999) (Int.negSucc 999999999) rfl
         have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
         have q292 := fun (q258 : Oom.Miss false q260 → False) (q261 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q259 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
           (Int.negSucc 0) q259 (Oom.dot (Int.ofNat 100000) q208 q103))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q259 q41)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.negSucc 0) q259 q21)) → False) (q262 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999) q208 Oom.dotZ))) (q263 : Oom.Miss false q20) (q264 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
           (Oom.dot (Int.negSucc 999899999) q208 q103))) (q265 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999) q208 q41))) (q266 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.negSucc 999999999) q208 q21))) => have q290 := (fun (q268 : Oom.Holds false q260) => have q272 := (Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q262 q268 :);
           have q278 := (Oom.fuse_pos _ _ _ _ _ _ q277 rfl rfl rfl true _ q264 q268 :); have q283 := (Oom.fuse_pos _ _ _ _ _ _ q282 rfl rfl rfl true _ q265 q268 :);
           have q289 := (Oom.fuse_pos _ _ _ _ _ _ q288 rfl rfl rfl true _ q266 q268 :); (q261 q272 q263 q278 q283 q289 :) :); (Oom.pivot _ _ (fun (q267 : Oom.Miss false q260) => q258 q267) q290 :)
         let q294 := Oom.L (c.r ^ shield 1000000000)
         have q295 := Oom.eq_le _ (L2 c) (@Eq.refl ℕ (c.r ^ shield 1000000000))
         have q297 := fun (q293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q259 (Oom.dot (Int.negSucc 0) q294 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q295 (@Oom.Order.restore _ _ _ _
           (@Oom.Order.step _ _ q294 q259 _ _ rfl) q293)
         have q298 := Oom.fuse_right _ _ _ _ _ _ q176 q208 (Int.negSucc 999999999) (Int.ofNat 1000000000) rfl
         have q299 := Oom.fuse_left _ _ _ _ _ _ q298 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q259 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q302 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 1000000000)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
         have q303 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
         have q304 := Oom.fuse_right _ _ _ _ _ _ q303 q208 (Int.negSucc 999999999) (Int.ofNat 1) rfl
         let q305 := Oom.L c.r
         have q306 := Oom.fuse_left _ _ _ _ _ _ q304 q305 (Int.negSucc 999999999) (Int.negSucc 0) rfl
         have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q294 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         let q310 := Oom.L (2 ^ c.R)
         have q312 := fun (q309 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.negSucc 0) q310 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c)))
           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q310 q305 _ _ rfl) q309)
         have q313 := Oom.fuse_right _ _ _ _ _ _ q176 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q314 := Oom.fuse_left _ _ _ _ _ _ q313 q310 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q317 := Oom.fuse_cancel _ _ _ _ _ _ q8 q208 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q310 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q320 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q310 (Oom.dot (Int.negSucc 0) q208 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R)))
         have q321 := Oom.fuse_pos _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q320
         have q322 := Oom.fuse_neg _ _ _ _ _ _ q316 rfl rfl rfl false false q321
         have q323 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q312 q322)
         have q324 := Oom.fuse_cancel _ _ _ _ _ _ q317 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q326 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q323
         have q327 := Oom.fuse_neg _ _ _ _ _ _ q308 rfl rfl rfl false false q326
         have q328 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 (Oom.dot (Int.negSucc 999999999) q305 Oom.dotZ)))) _ q302 q327
         have q329 := Oom.fuse_cancel _ _ _ _ _ _ q8 q208 (Int.ofNat 1000000000) (Int.negSucc 999999999) rfl
         have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q328)
         have q333 := Oom.fuse_neg _ _ _ _ _ _ q301 rfl rfl rfl false false q332
         let q335 := Oom.L (L2 c * q2)
         let q336 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q335 (Oom.dot (Int.negSucc 0) q259 q19))
         let q338 := Oom.dot (Int.ofNat 100000) q208 (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ)
         let q339 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q335 q338)
         have q348 := Oom.fuse_right _ _ _ _ _ _ q8 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q349 := Oom.fuse_left _ _ _ _ _ _ q348 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q350 := Oom.fuse_left _ _ _ _ _ _ q349 q208 (Int.ofNat 100000) (Int.ofNat 100000) rfl
         have q351 := Oom.fuse_right _ _ _ _ _ _ q350 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q335 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
         have q355 := Oom.fuse_left _ _ _ _ _ _ q348 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q356 := Oom.fuse_right _ _ _ _ _ _ q355 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q335 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q360 := Oom.fuse_right _ _ _ _ _ _ q284 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q361 := Oom.fuse_right _ _ _ _ _ _ q360 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q335 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q366 := fun (q334 : Oom.Miss false q336 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q259 Oom.dotZ)) → Oom.Miss false q20 → False) (q337 : Oom.Miss true q339 → Oom.Miss true (Oom.dot
           (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q335 (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q335 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
           (q340 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q259 Oom.dotZ))) (q341 : Oom.Miss false q20) (q342 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q259 (Oom.dot
           (Int.ofNat 100000) q208 q103)))) (q343 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q259 q41))) (q344 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q259 q21))) =>
           have q346 := (fun (q345 : Oom.Miss false q336) => q334 q345 q340 q341 :); have q365 := (fun (q347 : Oom.Holds false q336) => have q354 := (Oom.fuse_pos _ _ _ _ _ _ q353 rfl rfl rfl true _ q342 q347 :);
           have q359 := (Oom.fuse_pos _ _ _ _ _ _ q358 rfl rfl rfl true _ q343 q347 :); have q364 := (Oom.fuse_pos _ _ _ _ _ _ q363 rfl rfl rfl true _ q344 q347 :); (q337 q354 q359 q364 :) :); (Oom.pivot _ _ q346 q365 :)
         have q367 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (L2 c * q2))
         let q369 := Oom.dot (Int.negSucc 0) q335 Oom.dotZ
         let q370 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (z + 1)) q369)
         have q378 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q379 := Oom.fuse_right _ _ _ _ _ _ q378 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q383 := Oom.fuse_right _ _ _ _ _ _ q284 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q388 := fun (q368 : Oom.Miss true q370 → Oom.Miss true q339 → False) (q371 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1)) (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ))) → Oom.Miss false
           (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q372 : Oom.Miss true q339) (q373 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.negSucc 0) q335 (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ)))) (q374 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q335 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) => have q376 := (fun
           (q375 : Oom.Miss true q370) => q368 q375 q372 :); have q387 := (fun (q377 : Oom.Holds true q370) => have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl false _ q373 q377 :); have q386 := (Oom.fuse_pos _ _ _ _ _ _ q385
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q374 q377 :); (q371 q382 q386 :) :); (Oom.pivot _ _ q376 q387 :)
         let q390 := Oom.L (boost c * m)
         let q391 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q338)
         have q397 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q398 := Oom.fuse_right _ _ _ _ _ _ q397 q208 (Int.ofNat 100000) (Int.ofNat 100000) rfl
         have q399 := Oom.fuse_left _ _ _ _ _ _ q398 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q390 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
         have q405 := fun (q389 : Oom.Miss false q391 → False) (q392 : Oom.Miss true q370 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q390 q369)) → False) (q393 : Oom.Miss true q370) (q394 : Oom.Miss true q339) =>
           have q403 := (fun (q396 : Oom.Holds false q391) => have q402 := (Oom.fuse_pos _ _ _ _ _ _ q401 rfl rfl rfl true _ q394 q396 :); (q392 q393 q402 :) :); (Oom.pivot _ _ (fun (q395 : Oom.Miss false q391) => q389 q395) q403 :)
         have q406 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (boost c * m))
         have q407 := Oom.fuse_cancel _ _ _ _ _ _ q176 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q408 := Oom.fuse_right _ _ _ _ _ _ q407 q208 (Int.ofNat 100000) (Int.negSucc 99999) rfl
         have q409 := Oom.fuse_left _ _ _ _ _ _ q408 (Oom.L (boost c)) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q412 := Oom.eq_le (boost c) _ (@Eq.refl ℕ (c.r ^ shield 100000))
         have q413 := Oom.fuse_right _ _ _ _ _ _ q176 q208 (Int.ofNat 100000) (Int.negSucc 99999) rfl
         let q414 := Oom.L (c.r ^ shield 100000)
         have q415 := Oom.fuse_left _ _ _ _ _ _ q413 q414 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 (Oom.L (boost c)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q418 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 100000)) _ (shield_eq 100000) (@Eq.refl Bool true)
         have q419 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100000)
         have q420 := Oom.fuse_right _ _ _ _ _ _ q419 q208 (Int.ofNat 100000) (Int.negSucc 0) rfl
         have q421 := Oom.fuse_left _ _ _ _ _ _ q420 q305 (Int.ofNat 100000) (Int.ofNat 1) rfl
         have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q424 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
         have q425 := Oom.fuse_right _ _ _ _ _ _ q176 q208 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q426 := Oom.fuse_left _ _ _ _ _ _ q425 q310 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q429 := Oom.fuse_cancel _ _ _ _ _ _ q8 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q310 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q432 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 (Oom.dot (Int.ofNat 1) q208 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R)))
         have q433 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q432
         have q434 := Oom.fuse_neg _ _ _ _ _ _ q428 rfl rfl rfl false false q433
         have q435 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q305 (Oom.dot (Int.ofNat 1) q310 Oom.dotZ)))) _ q424 q434
         have q436 := Oom.fuse_cancel _ _ _ _ _ _ q429 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q438 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q435)
         have q439 := Oom.fuse_neg _ _ _ _ _ _ q423 rfl rfl rfl false false q438
         have q440 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000) (Int.ofNat 1)
         have q441 := Oom.fuse_right _ _ _ _ _ _ q440 q138 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999) rfl
         have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q208 (Int.negSucc 99999) (Int.ofNat 1) rfl
         have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q444 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q175 q206)
         have q445 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000) (Int.ofNat 100000000000000000000000000000000000000000000000000000000001)
         have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q138 (Int.negSucc 99999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q447 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000)
         have q448 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q447
         have q449 := Oom.fuse_pos _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q444
         have q450 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q247 q257)
         have q451 := Oom.fuse_pos _ _ _ _ _ _ q443 rfl rfl rfl true _ q449 q450
         have q452 := Oom.fuse_cancel _ _ _ _ _ _ q413 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q454 := Oom.fuse_neg _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q451
         have q455 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 (Oom.dot (Int.ofNat 100000) q305 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q414 Oom.dotZ))) _ q418 q439 q454
         have q456 := Oom.fuse_cancel _ _ _ _ _ _ q8 q208 (Int.negSucc 99999) (Int.ofNat 100000) rfl
         have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q414 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q455)
         have q460 := Oom.fuse_neg _ _ _ _ _ _ q417 rfl rfl rfl false false q459
         have q461 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (boost c)) (Oom.dot (Int.ofNat 1) q414 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q412) q460
         have q462 := Oom.fuse_cancel _ _ _ _ _ _ q456 (Oom.L (boost c)) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q464 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q461)
         have q465 := Oom.fuse_neg _ _ _ _ _ _ q411 rfl rfl rfl false false q464
         have q466 := Oom.fuse_right _ _ _ _ _ _ q176 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q467 := Oom.fuse_right _ _ _ _ _ _ q466 q208 (Int.ofNat 100000) (Int.negSucc 99999) rfl
         have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q470 := Oom.fuse_left _ _ _ _ _ _ q440 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q471 := Oom.fuse_right _ _ _ _ _ _ q470 q138 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999) rfl
         have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q208 (Int.negSucc 99999) (Int.ofNat 1) rfl
         have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000) (Int.ofNat 1)
         have q475 := Oom.fuse_left _ _ _ _ _ _ q474 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q138 (Int.negSucc 99999999999999999999999) (Int.ofNat 1) rfl
         have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 100000000000000000000000000000000000000000000000000000000000) rfl
         have q478 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000)
         have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q480 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
         have q481 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.negSucc 100000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) q480
         have q482 := Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base m))
         have q483 := Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl true _ q482 q444
         have q484 := Oom.fuse_pos _ _ _ _ _ _ q473 rfl rfl rfl true _ q483 q450
         have q485 := Oom.fuse_neg _ _ _ _ _ _ q469 rfl rfl rfl false false q484
         have q486 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q390 (Oom.dot (Int.ofNat 1) (Oom.L (boost c)) (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ))))) (Oom.Miss false (Oom.dot
           (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q390 Oom.dotZ))) _ (And.left q406) q465 q485
         let q488 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (z + 1 + boost c * m)) q369)
         have q494 := Oom.fuse_right _ _ _ _ _ _ q8 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q495 := Oom.fuse_left _ _ _ _ _ _ q494 (Oom.L (z + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 (Oom.L (z + 1 + boost c * m)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q499 := Oom.fuse_left _ _ _ _ _ _ q494 q390 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 (Oom.L (z + 1 + boost c * m)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q505 := fun (q487 : Oom.Miss true q488 → False) (q489 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1 + boost c * m)) (Oom.dot (Int.ofNat 1) (Oom.L (z + 1)) Oom.dotZ))) → Oom.Miss false
           (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1 + boost c * m)) (Oom.dot (Int.ofNat 1) q390 Oom.dotZ))) → False) (q490 : Oom.Miss true q370) (q491 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
           (Int.ofNat 1) q390 q369))) => have q503 := (fun (q493 : Oom.Holds true q488) => have q498 := (Oom.fuse_pos _ _ _ _ _ _ q497 rfl rfl rfl false _ q490 q493 :); have q502 := (Oom.fuse_pos _ _ _ _ _ _ q501 (@Eq.refl Bool true)
           (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q491 q493 :); (q489 q498 q502 :) :); (Oom.pivot _ _ (fun (q492 : Oom.Miss true q488) => q487 q492) q503 :)
         have q509 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (z + 1 + boost c * m))
         have q511 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (z + 1)))
         let q517 := Oom.dot (Int.ofNat 1) q16 Oom.dotZ
         let q518 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q138 (Oom.dot (Int.negSucc 0) (Oom.L m) q517))
         have q527 := Oom.fuse_nil (Int.ofNat 500000000) (Int.ofNat 1000000000000000000000000000) (Int.ofNat 500000000)
         have q528 := Oom.fuse_right _ _ _ _ _ _ q527 q16 (Int.ofNat 1) (Int.ofNat 2000000000000000000) rfl
         have q529 := Oom.fuse_right _ _ _ _ _ _ q528 (Oom.L m) (Int.negSucc 0) (Int.negSucc 1999999999999999999) rfl
         have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 500000000) rfl
         have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q533 := Oom.fuse_nil (Int.ofNat 500000000) (Int.ofNat 999900000000000000000000000) (Int.ofNat 500000000)
         have q534 := Oom.fuse_both _ _ _ _ _ _ q533 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1999799999999999999) rfl
         have q535 := Oom.fuse_both _ _ _ _ _ _ q534 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1999799999999999998) rfl
         have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q138 (Int.negSucc 999899999999999999999999999) (Int.ofNat 500000000) rfl
         have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
         have q539 := Oom.fuse_both _ _ _ _ _ _ q527 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1999999999999999999) rfl
         have q540 := Oom.fuse_left _ _ _ _ _ _ q539 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q541 := Oom.fuse_right _ _ _ _ _ _ q540 (Oom.L m) (Int.negSucc 0) (Int.negSucc 1999999999999999999) rfl
         have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
         have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
         have q545 := Oom.fuse_left _ _ _ _ _ _ q527 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q546 := Oom.fuse_both _ _ _ _ _ _ q545 q16 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1999999999999999999) rfl
         have q547 := Oom.fuse_right _ _ _ _ _ _ q546 (Oom.L m) (Int.negSucc 0) (Int.negSucc 1999999999999999999) rfl
         have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 500000000) rfl
         have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
         have q553 := fun (q516 : Oom.Miss false q518 → False) (q519 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999899999999999999999999999) q138 q103)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q41)) → Oom.Miss true (Oom.dot
           (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q21)) → False) (q520 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999) (Oom.L m) q44)))
           (q521 : Oom.Miss false q20) (q522 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1999799999999999998) (Oom.L m) q50))) (q523 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.negSucc 1999999999999999999) (Oom.L m) (Oom.dot (Int.ofNat 1) (Oom.L z) q46)))) (q524 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999) (Oom.L m) q48))) => have q551 := (fun
           (q526 : Oom.Holds false q518) => have q532 := (Oom.fuse_pos _ _ _ _ _ _ q531 rfl rfl rfl false _ q520 q526 :); have q538 := (Oom.fuse_pos _ _ _ _ _ _ q537 rfl rfl rfl true _ q522 q526 :);
           have q544 := (Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl true _ q523 q526 :); have q550 := (Oom.fuse_pos _ _ _ _ _ _ q549 rfl rfl rfl true _ q524 q526 :); (q519 q532 q521 q538 q544 q550 :) :);
           (Oom.pivot _ _ (fun (q525 : Oom.Miss false q518) => q516 q525) q551 :)
         let q555 := Oom.L (z + m)
         let q556 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ))
         let q558 := Oom.dot (Int.ofNat 500000000) q138 q517
         have q562 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q563 := Oom.fuse_right _ _ _ _ _ _ q562 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q564 := Oom.fuse_left _ _ _ _ _ _ q563 q138 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
         have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q570 := fun (q554 : Oom.Miss false q556 → False) (q557 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q555 q558)) → False) (q559 : Oom.Miss false q518) => have q568 := (fun
           (q561 : Oom.Holds false q556) => have q567 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q559 q561 :); (q557 q567 :) :); (Oom.pivot _ _ (fun (q560 : Oom.Miss false q556) => q554 q560) q568 :)
         have q571 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
         let q573 := Oom.L (c.r0 ^ shield 500000000 * q2)
         let q574 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q573 q558)
         have q579 := Oom.fuse_right _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q580 := Oom.fuse_right _ _ _ _ _ _ q579 q138 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
         have q581 := Oom.fuse_left _ _ _ _ _ _ q580 q555 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q573 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q587 := fun (q572 : Oom.Miss false q574 → False) (q575 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q573 (Oom.dot (Int.negSucc 0) q555 Oom.dotZ))) → False) (q576 : Oom.Miss false (Oom.dot
           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q555 q558))) => have q585 := (fun (q578 : Oom.Holds false q574) => have q584 := (Oom.fuse_pos _ _ _ _ _ _ q583 rfl rfl rfl false _ q576 q578 :); (q575 q584 :) :);
           (Oom.pivot _ _ (fun (q577 : Oom.Miss false q574) => q572 q577) q585 :)
         have q588 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000 * q2))
         have q589 := Oom.fuse_cancel _ _ _ _ _ _ q176 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q590 := Oom.fuse_right _ _ _ _ _ _ q589 q138 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
         let q591 := Oom.L (c.r0 ^ shield 500000000)
         have q592 := Oom.fuse_left _ _ _ _ _ _ q590 q591 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 q573 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q595 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000)) _ (shield_eq 500000000) (@Eq.refl Bool true)
         have q596 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500000000)
         have q597 := Oom.fuse_right _ _ _ _ _ _ q596 q138 (Int.ofNat 500000000) (Int.negSucc 0) rfl
         have q598 := Oom.fuse_left _ _ _ _ _ _ q597 (Oom.L c.r0) (Int.ofNat 500000000) (Int.ofNat 1) rfl
         have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q591 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q601 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
         have q602 := Oom.fuse_right _ _ _ _ _ _ q176 q138 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q603 := Oom.fuse_left _ _ _ _ _ _ q602 (Oom.L (2 ^ c.R0)) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q604 := Oom.fuse_cancel _ _ _ _ _ _ q603 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q606 := Oom.fuse_cancel _ _ _ _ _ _ q8 q138 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 (Oom.L (2 ^ c.R0)) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q609 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q138 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
         have q610 := Oom.fuse_pos _ _ _ _ _ _ q608 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q609
         have q611 := Oom.fuse_neg _ _ _ _ _ _ q605 rfl rfl rfl false false q610
         have q612 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ)))) _ q601 q611
         have q613 := Oom.fuse_cancel _ _ _ _ _ _ q606 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q615 := Oom.fuse_pos _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q612)
         have q616 := Oom.fuse_neg _ _ _ _ _ _ q600 rfl rfl rfl false false q615
         have q617 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 500000000000000000000000000000000000000000001)
         have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q138 (Int.negSucc 499999999) (Int.ofNat 1) rfl
         have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
         have q620 := Oom.fuse_pos _ _ _ _ _ _ q619 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q444
         have q621 := Oom.fuse_right _ _ _ _ _ _ q176 q138 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
         have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q591 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q624 := Oom.fuse_neg _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q620
         have q625 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 (Oom.dot (Int.ofNat 500000000) (Oom.L c.r0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q591 Oom.dotZ))) _ q595 q616 q624
         have q626 := Oom.fuse_cancel _ _ _ _ _ _ q8 q138 (Int.negSucc 499999999) (Int.ofNat 500000000) rfl
         have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 q591 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q629 := Oom.fuse_pos _ _ _ _ _ _ q628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q625)
         have q630 := Oom.fuse_neg _ _ _ _ _ _ q594 rfl rfl rfl false false q629
         have q631 := Oom.fuse_right _ _ _ _ _ _ q176 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q632 := Oom.fuse_right _ _ _ _ _ _ q631 q138 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
         have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q573 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q635 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 1)
         have q636 := Oom.fuse_left _ _ _ _ _ _ q635 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q138 (Int.negSucc 499999999) (Int.ofNat 1) rfl
         have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000000000000000000000000000000) rfl
         have q639 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000)
         have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q641 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q642 := Oom.fuse_pos _ _ _ _ _ _ q641 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base b))
         have q643 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
         have q644 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) q643
         have q645 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 500000000000000000000000000000000000000000000) rfl
         have q648 := Oom.fuse_pos _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q642 q644
         have q649 := Oom.fuse_pos _ _ _ _ _ _ q638 rfl rfl rfl true _ q648 q444
         have q650 := Oom.fuse_neg _ _ _ _ _ _ q634 rfl rfl rfl false false q649
         have q651 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q573 (Oom.dot (Int.ofNat 1) q591 q517)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q573 Oom.dotZ))) _ (And.left q588) q630 q650
         have q654 := fun (q652 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q573 (Oom.dot (Int.negSucc 0) q555 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ le (@Oom.Order.restore _ _ _ _
           (@Oom.Order.step _ _ q555 q573 _ _ rfl) q652)
         have q655 := Oom.combine _ _ _ q570 q571 (Oom.combine _ _ _ q587 q651 q654)
         let q658 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) (Oom.dot (Int.negSucc 1999799999999999999) (Oom.L z) q50))
         have q671 := Oom.fuse_both _ _ _ _ _ _ q67 q16 (Int.ofNat 2000000000000000000) (Int.ofNat 1999799999999999999) (Int.ofNat 3999600000000000000000000000000000000) rfl
         have q672 := Oom.fuse_right _ _ _ _ _ _ q671 (Oom.L z) (Int.negSucc 1999799999999999999) (Int.negSucc 3999599999999999999999999999999999999) rfl
         have q673 := Oom.fuse_cancel _ _ _ _ _ _ q672 (Oom.L m) (Int.negSucc 1999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q674 := Oom.fuse_both _ _ _ _ _ _ q673 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 1999999999999999999) (@Eq.refl ℤ (Int.ofNat 1999999999999999999))
         have q676 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999799999999999999) (Int.ofNat 1999800000000000000)
         have q677 := Oom.fuse_both _ _ _ _ _ _ q676 q16 (Int.ofNat 1999799999999999999) (Int.ofNat 1999799999999999999) (Int.ofNat 1999799999999999999) rfl
         have q678 := Oom.fuse_right _ _ _ _ _ _ q677 (Oom.L z) (Int.negSucc 1999799999999999999) (Int.negSucc 1999799999999999998) rfl
         have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 (Oom.L m) (Int.negSucc 1999799999999999998) (Int.ofNat 1) rfl
         have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q682 := Oom.fuse_both _ _ _ _ _ _ q67 q16 (Int.ofNat 1999999999999999999) (Int.ofNat 1999799999999999999) (Int.ofNat 3999599999999999999999999999999999999) rfl
         have q683 := Oom.fuse_both _ _ _ _ _ _ q682 (Oom.L z) (Int.ofNat 1) (Int.negSucc 1999799999999999999) (Int.negSucc 3999599999999999999999999999999999998) rfl
         have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 (Oom.L m) (Int.negSucc 1999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 2000000000000000002) (@Eq.refl ℤ (Int.ofNat 2000000000000000002))
         have q687 := Oom.fuse_both _ _ _ _ _ _ q68 q16 (Int.ofNat 1999999999999999999) (Int.ofNat 1999799999999999999) (Int.ofNat 3999599999999999999999999999999999999) rfl
         have q688 := Oom.fuse_right _ _ _ _ _ _ q687 (Oom.L z) (Int.negSucc 1999799999999999999) (Int.negSucc 3999599999999999999999999999999999999) rfl
         have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 (Oom.L m) (Int.negSucc 1999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 2000000000000000002) (@Eq.refl ℤ (Int.ofNat 2000000000000000002))
         have q693 := fun (q657 : Oom.Miss false q45 → Oom.Miss false q20 → Oom.Miss true q658 → Oom.Miss true q47 → Oom.Miss true q49 → False) (q659 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 1999999999999999999) (Oom.L m) q44)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1999799999999999998) (Oom.L m) q50)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
           (Oom.dot (Int.negSucc 1999999999999999999) (Oom.L m) (Oom.dot (Int.ofNat 1) (Oom.L z) q46))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999) (Oom.L m) q48)) → False)
           (q660 : Oom.Miss false q45) (q661 : Oom.Miss false q20) (q662 : Oom.Miss true q47) (q663 : Oom.Miss true q49) (q664 : Oom.Miss true (Oom.dot (Int.ofNat 1999999999999999999) Oom.dotU (Oom.dot
           (Int.negSucc 3999599999999999999999999999999999999) (Oom.L z) (Oom.dot (Int.ofNat 3999600000000000000000000000000000000) q16 Oom.dotZ)))) (q665 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
           (Int.negSucc 1999799999999999998) (Oom.L z) q50))) (q666 : Oom.Miss true (Oom.dot (Int.ofNat 2000000000000000002) Oom.dotU (Oom.dot (Int.negSucc 3999599999999999999999999999999999998) (Oom.L z) (Oom.dot
           (Int.ofNat 3999599999999999999999999999999999999) q16 Oom.dotZ)))) (q667 : Oom.Miss true (Oom.dot (Int.ofNat 2000000000000000002) Oom.dotU (Oom.dot (Int.negSucc 3999599999999999999999999999999999999) (Oom.L z) (Oom.dot
           (Int.ofNat 3999599999999999999999999999999999999) q16 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) => have q669 := (fun (q668 : Oom.Miss true q658) => q657 q660 q661 q668 q662 q663 :); have q692 := (fun
           (q670 : Oom.Holds true q658) => have q675 := (Oom.fuse_pos _ _ _ _ _ _ q674 rfl rfl rfl false _ q664 q670 :); have q681 := (Oom.fuse_pos _ _ _ _ _ _ q680 rfl rfl rfl true _ q665 q670 :);
           have q686 := (Oom.fuse_pos _ _ _ _ _ _ q685 rfl rfl rfl true _ q666 q670 :); have q691 := (Oom.fuse_pos _ _ _ _ _ _ q690 rfl rfl rfl true _ q667 q670 :); (q659 q675 q661 q681 q686 q691 :) :); (Oom.pivot _ _ q669 q692 :)
         let q695 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q138 (Oom.dot (Int.negSucc 0) (Oom.L z) q517))
         have q704 := Oom.fuse_right _ _ _ _ _ _ q528 (Oom.L z) (Int.negSucc 0) (Int.negSucc 1999999999999999999) rfl
         have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 500000000) rfl
         have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 499999999))
         have q708 := Oom.fuse_right _ _ _ _ _ _ q534 (Oom.L z) (Int.negSucc 0) (Int.negSucc 1999799999999999999) rfl
         have q709 := Oom.fuse_left _ _ _ _ _ _ q708 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q138 (Int.negSucc 999899999999999999999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
         have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 500000000))
         have q713 := Oom.fuse_both _ _ _ _ _ _ q539 (Oom.L z) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 1999999999999999998) rfl
         have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 500000000) rfl
         have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
         have q717 := Oom.fuse_right _ _ _ _ _ _ q546 (Oom.L z) (Int.negSucc 0) (Int.negSucc 1999999999999999999) rfl
         have q718 := Oom.fuse_cancel _ _ _ _ _ _ q717 q138 (Int.negSucc 999999999999999999999999999) (Int.ofNat 500000000) rfl
         have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
         have q723 := fun (q694 : Oom.Miss false q695 → False) (q696 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 Oom.dotZ)) → Oom.Miss false q20 → Oom.Miss true (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 999899999999999999999999999) q138 q103)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q41)) → Oom.Miss true (Oom.dot
           (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999) q138 q21)) → False) (q697 : Oom.Miss false q45) (q698 : Oom.Miss false q20) (q699 : Oom.Miss true q658) (q700 : Oom.Miss true q47)
           (q701 : Oom.Miss true q49) => have q721 := (fun (q703 : Oom.Holds false q695) => have q707 := (Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q697 q703 :);
           have q712 := (Oom.fuse_pos _ _ _ _ _ _ q711 rfl rfl rfl true _ q699 q703 :); have q716 := (Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q700 q703 :);
           have q720 := (Oom.fuse_pos _ _ _ _ _ _ q719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q701 q703 :); (q696 q707 q698 q712 q716 q720 :) :);
           (Oom.pivot _ _ (fun (q702 : Oom.Miss false q695) => q694 q702) q721 :)
         let q725 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q555 (Oom.dot (Int.negSucc 0) (Oom.L z) Oom.dotZ))
         have q730 := Oom.fuse_right _ _ _ _ _ _ q562 (Oom.L z) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q731 := Oom.fuse_left _ _ _ _ _ _ q730 q138 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
         have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q555 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q737 := fun (q724 : Oom.Miss false q725 → False) (q726 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q555 q558)) → False) (q727 : Oom.Miss false q695) => have q735 := (fun
           (q729 : Oom.Holds false q725) => have q734 := (Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl false _ q727 q729 :); (q726 q734 :) :); (Oom.pivot _ _ (fun (q728 : Oom.Miss false q725) => q724 q728) q735 :)
         have q738 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
         have q739 := Oom.combine _ _ _ q737 q738 (Oom.combine _ _ _ q587 q651 q654)
         have q742 := fun (q1 : Nat.lt (L2 c * q2) (z + 1 + boost c * m)) => have q508 := (fun (q506 : Oom.Miss true q488) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q335 _ _ q369 rfl) q506) :);
           have q510 := (Oom.combine _ _ _ q405 q486 (Oom.combine _ _ _ q505 q508 (And.left q509)) :); have q512 := (Oom.combine _ _ _ q366 q367 (Oom.combine _ _ _ q388 q510 q511) :); have q513 := (Oom.combine _ _ _ q292
           (Oom.FM.Forward.lift1 _ _ q297 q333) q512 :); have q514 := (Oom.combine _ _ _ q244 (Oom.FM.Forward.lift1 _ _ q247 q257) q513 :); have q515 := (Oom.combine _ _ _ q171 (Oom.FM.Forward.lift1 _ _ q175 q206) q514 :);
           have q656 := (Oom.combine _ _ _ q136 q515 (Oom.combine _ _ _ q553 q655 q514) :); have q740 := (Oom.combine _ _ _ q693 (Oom.combine _ _ _ q723 q739 q514) (Oom.combine _ _ _ q553 q655 q514) :);
           have q741 := (Oom.combine _ _ _ q38 q39 (Oom.combine _ _ _ q101 q656 q740) :); (Oom.combine _ _ _ q13 q14 q741 :)
         exact Nat.le_of_not_gt q742)) (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := b + 1
                                            let q3 := z + 1 + L2 c * (boost c * m)
                                            have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                            have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q14 := fun (q4 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q5 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) => have q7 := (fun (q6 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q4 q6 :); have q13 := (fun
                                              (q8 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q12 := (Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl false _ (Oom.miss_neg false
                                              (Int.negSucc 0) rfl) q8 :); (q5 q12 :) :); (Oom.pivot _ _ q7 q13 :)
                                            have q15 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                            let q17 := Oom.L q2
                                            let q18 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
                                            let q20 := Oom.dot (Int.negSucc 0) q17 Oom.dotZ
                                            let q21 := Oom.dot (Int.negSucc 0) Oom.dotU q20
                                            let q22 := Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                            let q23 := Oom.dot (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) Oom.dotU q22
                                            have q27 := Oom.fuse_right _ _ _ _ _ _ q9 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2999999999999999999999999999999999999999999999999999999999999998)
                                            have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q34 := @Eq.refl ℤ (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997)
                                            have q35 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) (Int.ofNat 0) (Int.negSucc 0) q34
                                            have q39 := fun (q16 : Oom.Miss false q18 → False) (q19 : Oom.Miss false q21 → Oom.Miss true q23 → False) (q24 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                              (Oom.L 1) Oom.dotZ))) => have q37 := (fun (q26 : Oom.Holds false q18) => have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) false _ q24 q26 :); have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q26 :); (q19 q30 q36 :) :);
                                              (Oom.pivot _ _ (fun (q25 : Oom.Miss false q18) => q16 q25) q37 :)
                                            have q40 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                            let q42 := Oom.dot (Int.ofNat 1) (Oom.L z) q20
                                            let q43 := Oom.dot (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) Oom.dotU q42
                                            let q45 := Oom.dot (Int.ofNat 6000000000000000000) q17 Oom.dotZ
                                            let q46 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999999) (Oom.L z) q45)
                                            let q47 := Oom.dot (Int.ofNat 5999999999999999999) q17 Oom.dotZ
                                            let q48 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999998) (Oom.L z) q47)
                                            let q49 := Oom.dot (Int.ofNat 5999999999999999999) q17 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                            let q50 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999999) (Oom.L z) q49)
                                            let q51 := Oom.dot (Int.ofNat 3999799999999999999) q17 Oom.dotZ
                                            have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6000000000000000000) (Int.ofNat 17999999999999999999999999999999999999999999999999999999999999988000000000000000001)
                                            have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q17 (Int.ofNat 6000000000000000000) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L z) (Int.negSucc 5999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q59 := @Eq.refl ℤ (Int.negSucc 17999999999999999999999999999999999999999999999999999999999999988000000000000000000)
                                            have q60 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.negSucc 0) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q59
                                            have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5999999999999999999) (Int.ofNat 17999999999999999996999999999999999999999999999999999999999999988000000000000000000)
                                            have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q17 (Int.ofNat 5999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.L z) (Int.negSucc 5999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q65 := @Eq.refl ℤ (Int.negSucc 17999999999999999996999999999999999999999999999999999999999999987999999999999999999)
                                            have q66 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 2) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q65
                                            have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6000000000000000000) (Int.ofNat 1)
                                            have q69 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q70 := Oom.fuse_both _ _ _ _ _ _ q69 q17 (Int.ofNat 5999999999999999999) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.L z) (Int.negSucc 5999999999999999999) (Int.ofNat 1) rfl
                                            have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 2) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997)
                                              (Int.negSucc 17999999999999999999999999999999999999999999999999999999999999987999999999999999997) rfl
                                            have q75 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 23998800000000000000000000000000000000)
                                              (Int.ofNat 71996399999999999999999999999999999999999999999999999999999999952002399999999999994000000000000000001)
                                            have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q17 (Int.ofNat 23998800000000000000000000000000000000) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 (Oom.L z) (Int.negSucc 23998799999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q78 := @Eq.refl ℤ (Int.negSucc 71996399999999999999999999999999999999999999999999999999999999952002399999999999994000000000000000000)
                                            have q79 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 5999999999999999999) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q78
                                            have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3999799999999999999) (Int.ofNat 11999399999999999996999999999999999999999999999999999999999999992000400000000000001)
                                            have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q17 (Int.ofNat 3999799999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.L z) (Int.negSucc 3999799999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q84 := @Eq.refl ℤ (Int.negSucc 11999399999999999996999999999999999999999999999999999999999999992000400000000000000)
                                            have q85 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 1) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q84
                                            have q87 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 23998799999999999999999999999999999999)
                                              (Int.ofNat 71996399999999999999999999999999999996999999999999999999999999952002399999999999994000000000000000000)
                                            have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q17 (Int.ofNat 23998799999999999999999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L z) (Int.negSucc 23998799999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q90 := @Eq.refl ℤ (Int.negSucc 71996399999999999999999999999999999996999999999999999999999999952002399999999999993999999999999999999)
                                            have q91 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 6000000000000000002) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) (Int.negSucc 0) q90
                                            have q93 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 23998800000000000000000000000000000000) (Int.ofNat 1)
                                            have q94 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q95 := Oom.fuse_both _ _ _ _ _ _ q94 q17 (Int.ofNat 23998799999999999999999999999999999999) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.L z) (Int.negSucc 23998799999999999999999999999999999999) (Int.ofNat 1) rfl
                                            have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 6000000000000000002) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997)
                                              (Int.negSucc 71996399999999999999999999999999999999999999999999999999999999952002399999999999993999999999999999997) rfl
                                            have q102 := fun (q41 : Oom.Miss false q21 → Oom.Miss true q43 → Oom.Miss true q23 → False) (q44 : Oom.Miss false q46 → Oom.Miss false q21 → Oom.Miss true q48 → Oom.Miss true q50 → Oom.Miss true
                                              (Oom.dot (Int.ofNat 5999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 23998799999999999999999999999999999999) (Oom.L z) (Oom.dot
                                              (Int.ofNat 23998800000000000000000000000000000000) q17 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 3999799999999999998) (Oom.L z) q51)) → Oom.Miss true
                                              (Oom.dot (Int.ofNat 6000000000000000002) Oom.dotU (Oom.dot (Int.negSucc 23998799999999999999999999999999999998) (Oom.L z) (Oom.dot
                                              (Int.ofNat 23998799999999999999999999999999999999) q17 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 6000000000000000002) Oom.dotU (Oom.dot (Int.negSucc 23998799999999999999999999999999999999)
                                              (Oom.L z) (Oom.dot (Int.ofNat 23998799999999999999999999999999999999) q17 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q52 : Oom.Miss false q21) (q53 : Oom.Miss true q23) =>
                                              have q73 := (Oom.weaken true true (Int.negSucc 17999999999999999999999999999999999999999999999999999999999999987999999999999999997)
                                              (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) q22 rfl q53 :); have q98 := (Oom.weaken true true
                                              (Int.negSucc 71996399999999999999999999999999999999999999999999999999999999952002399999999999993999999999999999997)
                                              (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) q22 rfl q53 :); have q100 := (fun (q55 : Oom.Holds true q43) =>
                                              have q61 := (Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55 :); have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ (Oom.miss_neg true
                                              (Int.negSucc 0) rfl) q55 :); have q74 := (Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q73 q55 :);
                                              have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55 :); have q86 := (Oom.fuse_pos _ _ _ _ _ _ q85 rfl rfl rfl true _ (Oom.miss_neg true
                                              (Int.negSucc 0) rfl) q55 :); have q92 := (Oom.fuse_pos _ _ _ _ _ _ q91 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55 :); have q99 := (Oom.fuse_pos _ _ _ _ _ _ q97
                                              (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q98 q55 :); (q44 q61 q52 q67 q74 q80 q86 q92 q99 :) :);
                                              (Oom.pivot _ _ (fun (q54 : Oom.Miss true q43) => q41 q52 q54 q53) q100 :)
                                            let q104 := Oom.dot (Int.ofNat 1) (Oom.L m) q20
                                            let q105 := Oom.dot (Int.negSucc 1999899999999999999999999999999999999999999999999999999999999998) Oom.dotU q104
                                            have q113 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6000000000000000000) (Int.ofNat 11999399999999999999999999999999999999999999999999999999999999994000000000000000001)
                                            have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q17 (Int.ofNat 6000000000000000000) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 (Oom.L m) (Int.negSucc 5999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q116 := @Eq.refl ℤ (Int.negSucc 11999399999999999999999999999999999999999999999999999999999999994000000000000000000)
                                            have q117 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999899999999999999999999999999999999999999999999999999999999998) (Int.negSucc 0) q116
                                            have q119 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3999799999999999999) (Int.ofNat 7999200019999999998000099999999999999999999999999999999999999996000200000000000000)
                                            have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q17 (Int.ofNat 3999799999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 (Oom.L m) (Int.negSucc 3999799999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q122 := @Eq.refl ℤ (Int.negSucc 7999200019999999998000099999999999999999999999999999999999999996000199999999999999)
                                            have q123 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 1) (Int.negSucc 1999899999999999999999999999999999999999999999999999999999999998) (Int.negSucc 0) q122
                                            have q125 := Oom.fuse_both _ _ _ _ _ _ q68 q17 (Int.ofNat 5999999999999999999) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q126 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.L m) (Int.negSucc 5999999999999999999) (Int.ofNat 1) rfl
                                            have q128 := @Eq.refl ℤ (Int.negSucc 11999399999999999999999999999999999999999999999999999999999999993999999999999999997)
                                            have q129 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 2) (Int.negSucc 1999899999999999999999999999999999999999999999999999999999999998)
                                              (Int.negSucc 11999399999999999999999999999999999999999999999999999999999999993999999999999999997) q128
                                            have q132 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.L m) (Int.negSucc 5999999999999999999) (Int.ofNat 1) rfl
                                            have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 2) (Int.negSucc 1999899999999999999999999999999999999999999999999999999999999998)
                                              (Int.negSucc 11999399999999999999999999999999999999999999999999999999999999993999999999999999997) rfl
                                            have q137 := fun (q103 : Oom.Miss false q21 → Oom.Miss true q105 → Oom.Miss true q43 → Oom.Miss true q23 → False) (q106 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 5999999999999999999) (Oom.L m) q45)) → Oom.Miss false q21 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 3999799999999999998) (Oom.L m) q51)) → Oom.Miss true
                                              (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999999) (Oom.L m) (Oom.dot (Int.ofNat 1) (Oom.L z) q47))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                              (Int.negSucc 5999999999999999999) (Oom.L m) q49)) → False) (q107 : Oom.Miss false q21) (q108 : Oom.Miss true q43) (q109 : Oom.Miss true q23) => have q111 := (fun (q110 : Oom.Miss true q105) =>
                                              q103 q107 q110 q108 q109 :); have q130 := (Oom.weaken true true (Int.negSucc 11999399999999999999999999999999999999999999999999999999999999993999999999999999997)
                                              (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) q42 rfl q108 :); have q134 := (Oom.weaken true true
                                              (Int.negSucc 11999399999999999999999999999999999999999999999999999999999999993999999999999999997) (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) q22 rfl q109 :);
                                              have q136 := (fun (q112 : Oom.Holds true q105) => have q118 := (Oom.fuse_pos _ _ _ _ _ _ q117 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q112 :);
                                              have q124 := (Oom.fuse_pos _ _ _ _ _ _ q123 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q112 :); have q131 := (Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q130 q112 :); have q135 := (Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q134 q112 :);
                                              (q106 q118 q107 q124 q131 q135 :) :); (Oom.pivot _ _ q111 q136 :)
                                            let q139 := Oom.V c.R0
                                            let q140 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q139 Oom.dotZ)
                                            have q148 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000000000000000000000000000) (Int.ofNat 3000000000000000000000000000000000000000000000000000000000000001)
                                            have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q150 := @Eq.refl ℤ (Int.negSucc 3000000000000000000000000000000000000000000000000000000000000000)
                                            have q151 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q150
                                            have q153 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999900000000000000000000000) (Int.ofNat 1)
                                            have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q155 := Oom.fuse_left _ _ _ _ _ _ q154 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q139 (Int.negSucc 1999899999999999999999999999) (Int.ofNat 1) rfl
                                            have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999)
                                              (Int.negSucc 1999899999999999999999999999999999999999999999999999999999999998) rfl
                                            have q159 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000000000000000000000000000) (Int.ofNat 1)
                                            have q160 := Oom.fuse_left _ _ _ _ _ _ q159 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q161 := Oom.fuse_left _ _ _ _ _ _ q160 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 1) rfl
                                            have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999)
                                              (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) rfl
                                            have q165 := Oom.fuse_left _ _ _ _ _ _ q159 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q166 := Oom.fuse_left _ _ _ _ _ _ q165 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 1) rfl
                                            have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999)
                                              (Int.negSucc 2999999999999999999999999999999999999999999999999999999999999997) rfl
                                            have q172 := fun (q138 : Oom.Miss false q140 → False) (q141 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 2999999999999999999999999999) q139 Oom.dotZ)) → Oom.Miss false q21 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                              (Int.negSucc 1999899999999999999999999999) q139 q104)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q42)) → Oom.Miss true (Oom.dot
                                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q22)) → False) (q142 : Oom.Miss false q21) (q143 : Oom.Miss true q105) (q144 : Oom.Miss true q43)
                                              (q145 : Oom.Miss true q23) => have q170 := (fun (q147 : Oom.Holds false q140) => have q152 := (Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q147 :); have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 rfl rfl rfl true _ q143 q147 :);
                                              have q164 := (Oom.fuse_pos _ _ _ _ _ _ q163 rfl rfl rfl true _ q144 q147 :); have q169 := (Oom.fuse_pos _ _ _ _ _ _ q168 rfl rfl rfl true _ q145 q147 :); (q141 q152 q142 q158 q164 q169 :) :);
                                              (Oom.pivot _ _ (fun (q146 : Oom.Miss false q140) => q138 q146) q170 :)
                                            let q174 := Oom.V (shield 1000000000000000000 * c.M)
                                            have q176 := fun (q173 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q139 (Oom.dot (Int.negSucc 0) q174 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q174 q139 _ _ rfl) q173)
                                            have q177 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                            have q178 := Oom.fuse_left _ _ _ _ _ _ q177 q174 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q180 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                            have q181 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q180
                                            have q182 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                            have q183 := Oom.fuse_left _ _ _ _ _ _ q182 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                            have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 q174 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q180
                                            have q186 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                            have q190 := fun (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                              Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q188)
                                            have q191 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                            have q192 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q191)
                                            have q193 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                            have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q192
                                            have q196 := Oom.fuse_left _ _ _ _ _ _ q177 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                            have q199 := Oom.fuse_neg _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
                                            have q200 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q190 q199)
                                            have q201 := Oom.fuse_pos _ _ _ _ _ _ q187 rfl rfl rfl true _ Oom.miss_zero q200
                                            have q202 := Oom.fuse_neg _ _ _ _ _ _ q185 rfl rfl rfl false false q201
                                            have q203 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q174 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q202
                                            have q204 := Oom.fuse_cancel _ _ _ _ _ _ q9 q174 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                            have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q203)
                                            have q207 := Oom.fuse_neg _ _ _ _ _ _ q181 rfl rfl rfl false false q206
                                            let q209 := Oom.V c.R
                                            let q210 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 999999999999999999) q139 Oom.dotZ))
                                            have q219 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000000000) (Int.ofNat 1)
                                            have q220 := Oom.fuse_right _ _ _ _ _ _ q219 q139 (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999999999999999) rfl
                                            have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q209 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                            have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q224 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999900000) (Int.ofNat 1)
                                            have q225 := Oom.fuse_left _ _ _ _ _ _ q224 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q226 := Oom.fuse_left _ _ _ _ _ _ q225 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q227 := Oom.fuse_right _ _ _ _ _ _ q226 q139 (Int.negSucc 999999999999999999) (Int.negSucc 1999899999999999999999999999) rfl
                                            have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q209 (Int.negSucc 1999899999) (Int.ofNat 1) rfl
                                            have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                            have q231 := Oom.fuse_left _ _ _ _ _ _ q219 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q232 := Oom.fuse_left _ _ _ _ _ _ q231 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q233 := Oom.fuse_right _ _ _ _ _ _ q232 q139 (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999999999999999) rfl
                                            have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q209 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                            have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                            have q237 := Oom.fuse_left _ _ _ _ _ _ q219 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q238 := Oom.fuse_left _ _ _ _ _ _ q237 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q239 := Oom.fuse_right _ _ _ _ _ _ q238 q139 (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999999999999999) rfl
                                            have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q209 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                            have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                            have q245 := fun (q208 : Oom.Miss false q210 → False) (q211 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 2999999999) q209 Oom.dotZ)) → Oom.Miss false q21 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1999899999) q209 q104)) → Oom.Miss true (Oom.dot
                                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q209 q42)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q209 q22)) → False) (q212 : Oom.Miss false
                                              (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 Oom.dotZ))) (q213 : Oom.Miss false q21) (q214 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                              (Int.negSucc 1999899999999999999999999999) q139 q104))) (q215 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q42)))
                                              (q216 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q22))) => have q243 := (fun (q218 : Oom.Holds false q210) =>
                                              have q223 := (Oom.fuse_pos _ _ _ _ _ _ q222 rfl rfl rfl false _ q212 q218 :); have q230 := (Oom.fuse_pos _ _ _ _ _ _ q229 rfl rfl rfl true _ q214 q218 :);
                                              have q236 := (Oom.fuse_pos _ _ _ _ _ _ q235 rfl rfl rfl true _ q215 q218 :); have q242 := (Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl true _ q216 q218 :); (q211 q223 q213 q230 q236 q242 :) :);
                                              (Oom.pivot _ _ (fun (q217 : Oom.Miss false q210) => q208 q217) q243 :)
                                            have q248 := fun (q246 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) =>
                                              Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q209 _ _ rfl) q246)
                                            have q249 := Oom.fuse_right _ _ _ _ _ _ q177 q139 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                            have q250 := Oom.fuse_left _ _ _ _ _ _ q249 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q209 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q253 := Oom.fuse_cancel _ _ _ _ _ _ q9 q139 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                            have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q256 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q139 Oom.dotZ)))
                                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                            have q257 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q256
                                            have q258 := Oom.fuse_neg _ _ _ _ _ _ q252 rfl rfl rfl false false q257
                                            let q260 := Oom.L (H2 c)
                                            let q261 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q260 (Oom.dot (Int.negSucc 2999999999) q209 Oom.dotZ))
                                            have q270 := Oom.fuse_right _ _ _ _ _ _ q9 q209 (Int.negSucc 2999999999) (Int.negSucc 2999999999) rfl
                                            have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q260 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q274 := Oom.fuse_left _ _ _ _ _ _ q9 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q275 := Oom.fuse_left _ _ _ _ _ _ q274 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q276 := Oom.fuse_both _ _ _ _ _ _ q275 q209 (Int.ofNat 1000100000) (Int.negSucc 2999999999) (Int.negSucc 1999899999) rfl
                                            have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q260 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                            have q280 := Oom.fuse_left _ _ _ _ _ _ q274 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q281 := Oom.fuse_right _ _ _ _ _ _ q280 q209 (Int.negSucc 2999999999) (Int.negSucc 2999999999) rfl
                                            have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q260 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                            have q285 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q286 := Oom.fuse_left _ _ _ _ _ _ q285 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q287 := Oom.fuse_right _ _ _ _ _ _ q286 q209 (Int.negSucc 2999999999) (Int.negSucc 2999999999) rfl
                                            have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q260 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                            have q293 := fun (q259 : Oom.Miss false q261 → False) (q262 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q260 Oom.dotZ)) → Oom.Miss false q21 → Oom.Miss true
                                              (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q260 (Oom.dot (Int.ofNat 1000100000) q209 q104))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                              (Int.negSucc 0) q260 q42)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q260 q22)) → False) (q263 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 2999999999) q209 Oom.dotZ))) (q264 : Oom.Miss false q21) (q265 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1999899999) q209 q104))) (q266 : Oom.Miss true
                                              (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q209 q42))) (q267 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999) q209 q22))) =>
                                              have q291 := (fun (q269 : Oom.Holds false q261) => have q273 := (Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q263 q269 :);
                                              have q279 := (Oom.fuse_pos _ _ _ _ _ _ q278 rfl rfl rfl true _ q265 q269 :); have q284 := (Oom.fuse_pos _ _ _ _ _ _ q283 rfl rfl rfl true _ q266 q269 :);
                                              have q290 := (Oom.fuse_pos _ _ _ _ _ _ q289 rfl rfl rfl true _ q267 q269 :); (q262 q273 q264 q279 q284 q290 :) :); (Oom.pivot _ _ (fun (q268 : Oom.Miss false q261) => q259 q268) q291 :)
                                            let q295 := Oom.L (c.r ^ shield 3000000000)
                                            have q296 := Oom.eq_le _ (H2 c) (@Eq.refl ℕ (c.r ^ shield 3000000000))
                                            have q298 := fun (q294 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q260 (Oom.dot (Int.negSucc 0) q295 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q296
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q295 q260 _ _ rfl) q294)
                                            have q299 := Oom.fuse_right _ _ _ _ _ _ q177 q209 (Int.negSucc 2999999999) (Int.ofNat 3000000000) rfl
                                            have q300 := Oom.fuse_left _ _ _ _ _ _ q299 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q260 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q303 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 3000000000)) _ (shield_eq 3000000000) (@Eq.refl Bool true)
                                            have q304 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3000000000)
                                            have q305 := Oom.fuse_right _ _ _ _ _ _ q304 q209 (Int.negSucc 2999999999) (Int.ofNat 1) rfl
                                            let q306 := Oom.L c.r
                                            have q307 := Oom.fuse_left _ _ _ _ _ _ q305 q306 (Int.negSucc 2999999999) (Int.negSucc 0) rfl
                                            have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q295 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            let q311 := Oom.L (2 ^ c.R)
                                            have q313 := fun (q310 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q306 (Oom.dot (Int.negSucc 0) q311 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                              (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q311 q306 _ _ rfl) q310)
                                            have q314 := Oom.fuse_right _ _ _ _ _ _ q177 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q315 := Oom.fuse_left _ _ _ _ _ _ q314 q311 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q306 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q318 := Oom.fuse_cancel _ _ _ _ _ _ q9 q209 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q311 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q321 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q311 (Oom.dot (Int.negSucc 0) q209 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R)))
                                            have q322 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q321
                                            have q323 := Oom.fuse_neg _ _ _ _ _ _ q317 rfl rfl rfl false false q322
                                            have q324 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q313 q323)
                                            have q325 := Oom.fuse_cancel _ _ _ _ _ _ q318 q306 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q327 := Oom.fuse_pos _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q324
                                            have q328 := Oom.fuse_neg _ _ _ _ _ _ q309 rfl rfl rfl false false q327
                                            have q329 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q295 (Oom.dot (Int.negSucc 2999999999) q306 Oom.dotZ)))) _ q303 q328
                                            have q330 := Oom.fuse_cancel _ _ _ _ _ _ q9 q209 (Int.ofNat 3000000000) (Int.negSucc 2999999999) rfl
                                            have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q295 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q329)
                                            have q334 := Oom.fuse_neg _ _ _ _ _ _ q302 rfl rfl rfl false false q333
                                            let q336 := Oom.L (H2 c * q2)
                                            let q337 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q336 (Oom.dot (Int.negSucc 0) q260 q20))
                                            let q339 := Oom.dot (Int.ofNat 1000100000) q209 (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ)
                                            let q340 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q336 q339)
                                            have q349 := Oom.fuse_right _ _ _ _ _ _ q9 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q350 := Oom.fuse_left _ _ _ _ _ _ q349 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q351 := Oom.fuse_left _ _ _ _ _ _ q350 q209 (Int.ofNat 1000100000) (Int.ofNat 1000100000) rfl
                                            have q352 := Oom.fuse_right _ _ _ _ _ _ q351 q260 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q336 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                            have q356 := Oom.fuse_left _ _ _ _ _ _ q349 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q357 := Oom.fuse_right _ _ _ _ _ _ q356 q260 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q336 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                            have q361 := Oom.fuse_right _ _ _ _ _ _ q285 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q362 := Oom.fuse_right _ _ _ _ _ _ q361 q260 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q336 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                            have q367 := fun (q335 : Oom.Miss false q337 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q260 Oom.dotZ)) → Oom.Miss false q21 → False)
                                              (q338 : Oom.Miss true q340 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q336 (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ))) → Oom.Miss true (Oom.dot
                                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q336 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q341 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 0) q260 Oom.dotZ))) (q342 : Oom.Miss false q21) (q343 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q260 (Oom.dot (Int.ofNat 1000100000) q209 q104))))
                                              (q344 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q260 q42))) (q345 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q260 q22))) =>
                                              have q347 := (fun (q346 : Oom.Miss false q337) => q335 q346 q341 q342 :); have q366 := (fun (q348 : Oom.Holds false q337) =>
                                              have q355 := (Oom.fuse_pos _ _ _ _ _ _ q354 rfl rfl rfl true _ q343 q348 :); have q360 := (Oom.fuse_pos _ _ _ _ _ _ q359 rfl rfl rfl true _ q344 q348 :);
                                              have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl true _ q345 q348 :); (q338 q355 q360 q365 :) :); (Oom.pivot _ _ q347 q366 :)
                                            have q368 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (H2 c * q2))
                                            let q370 := Oom.dot (Int.negSucc 0) q336 Oom.dotZ
                                            let q371 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (z + 1)) q370)
                                            have q379 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q380 := Oom.fuse_right _ _ _ _ _ _ q379 q336 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                            have q384 := Oom.fuse_right _ _ _ _ _ _ q285 q336 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 (Oom.L (z + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                            have q389 := fun (q369 : Oom.Miss true q371 → Oom.Miss true q340 → False) (q372 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1)) (Oom.dot (Int.ofNat 1)
                                              (Oom.L z) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (z + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q373 : Oom.Miss true q340)
                                              (q374 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q336 (Oom.dot (Int.ofNat 1) (Oom.L z) Oom.dotZ)))) (q375 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                              (Int.negSucc 0) q336 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) => have q377 := (fun (q376 : Oom.Miss true q371) => q369 q376 q373 :); have q388 := (fun (q378 : Oom.Holds true q371) =>
                                              have q383 := (Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl false _ q374 q378 :); have q387 := (Oom.fuse_pos _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) false _ q375 q378 :); (q372 q383 q387 :) :); (Oom.pivot _ _ q377 q388 :)
                                            let q391 := Oom.L (L2 c * (boost c * m))
                                            let q392 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q391 q339)
                                            have q398 := Oom.fuse_right _ _ _ _ _ _ q9 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q399 := Oom.fuse_right _ _ _ _ _ _ q398 q209 (Int.ofNat 1000100000) (Int.ofNat 1000100000) rfl
                                            have q400 := Oom.fuse_left _ _ _ _ _ _ q399 q336 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q391 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                            have q406 := fun (q390 : Oom.Miss false q392 → False) (q393 : Oom.Miss true q371 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q391 q370)) → False)
                                              (q394 : Oom.Miss true q371) (q395 : Oom.Miss true q340) => have q404 := (fun (q397 : Oom.Holds false q392) => have q403 := (Oom.fuse_pos _ _ _ _ _ _ q402 rfl rfl rfl true _ q395 q397 :);
                                              (q393 q394 q403 :) :); (Oom.pivot _ _ (fun (q396 : Oom.Miss false q392) => q390 q396) q404 :)
                                            let q408 := Oom.L (boost c * m)
                                            have q410 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (L2 c * (boost c * m)))
                                            have q412 := fun (q407 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q391 (Oom.dot (Int.ofNat 1) q408 (Oom.dot (Int.ofNat 1) (Oom.L (L2 c)) Oom.dotZ)))))
                                              (q409 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q391 Oom.dotZ))) => And.left q410 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q391 _ _ _
                                              (@Oom.Order.step _ _ _ q408 _ _ rfl) rfl) q407) q409
                                            have q413 := Oom.fuse_right _ _ _ _ _ _ q177 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q414 := Oom.fuse_right _ _ _ _ _ _ q413 q209 (Int.ofNat 1000100000) (Int.negSucc 1000099999) rfl
                                            have q415 := Oom.fuse_left _ _ _ _ _ _ q414 (Oom.L (L2 c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q416 := Oom.fuse_left _ _ _ _ _ _ q415 q408 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q419 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q420 := Oom.fuse_both _ _ _ _ _ _ q419 q209 (Int.negSucc 1000099999) (Int.ofNat 100000) (Int.negSucc 999999999) rfl
                                            have q421 := Oom.fuse_left _ _ _ _ _ _ q420 (Oom.L (L2 c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 q408 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q424 := Oom.eq_le (L2 c) _ (@Eq.refl ℕ (c.r ^ shield 1000000000))
                                            have q425 := Oom.fuse_right _ _ _ _ _ _ q177 q209 (Int.ofNat 1000000000) (Int.negSucc 999999999) rfl
                                            let q426 := Oom.L (c.r ^ shield 1000000000)
                                            have q427 := Oom.fuse_left _ _ _ _ _ _ q425 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 (Oom.L (L2 c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q430 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 1000000000)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                            have q431 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                            have q432 := Oom.fuse_right _ _ _ _ _ _ q431 q209 (Int.ofNat 1000000000) (Int.negSucc 0) rfl
                                            have q433 := Oom.fuse_left _ _ _ _ _ _ q432 q306 (Int.ofNat 1000000000) (Int.ofNat 1) rfl
                                            have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q436 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                                            have q437 := Oom.fuse_right _ _ _ _ _ _ q177 q209 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q438 := Oom.fuse_left _ _ _ _ _ _ q437 q311 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q306 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q441 := Oom.fuse_cancel _ _ _ _ _ _ q9 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q311 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q444 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q311 (Oom.dot (Int.ofNat 1) q209 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R)))
                                            have q445 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q444
                                            have q446 := Oom.fuse_neg _ _ _ _ _ _ q440 rfl rfl rfl false false q445
                                            have q447 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q306 (Oom.dot (Int.ofNat 1) q311 Oom.dotZ)))) _ q436 q446
                                            have q448 := Oom.fuse_cancel _ _ _ _ _ _ q441 q306 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q450 := Oom.fuse_pos _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q447)
                                            have q451 := Oom.fuse_neg _ _ _ _ _ _ q435 rfl rfl rfl false false q450
                                            have q452 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000) (Int.ofNat 1)
                                            have q453 := Oom.fuse_right _ _ _ _ _ _ q452 q139 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999) rfl
                                            have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q209 (Int.negSucc 999999999) (Int.ofNat 1) rfl
                                            have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q456 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q176 q207)
                                            have q457 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000001)
                                            have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q139 (Int.negSucc 999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q459 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000)
                                            have q460 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q459
                                            have q461 := Oom.fuse_pos _ _ _ _ _ _ q460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q456
                                            have q462 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q248 q258)
                                            have q463 := Oom.fuse_pos _ _ _ _ _ _ q455 rfl rfl rfl true _ q461 q462
                                            have q464 := Oom.fuse_cancel _ _ _ _ _ _ q425 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q466 := Oom.fuse_neg _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q463
                                            have q467 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q426 (Oom.dot (Int.ofNat 1000000000) q306 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q426 Oom.dotZ))) _ q430 q451 q466
                                            have q468 := Oom.fuse_cancel _ _ _ _ _ _ q9 q209 (Int.negSucc 999999999) (Int.ofNat 1000000000) rfl
                                            have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q426 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q471 := Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q467)
                                            have q472 := Oom.fuse_neg _ _ _ _ _ _ q429 rfl rfl rfl false false q471
                                            have q473 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (L2 c)) (Oom.dot (Int.ofNat 1) q426 Oom.dotZ)))) _
                                              (Oom.Laws.L_leRow _ _ q424) q472
                                            have q474 := Oom.fuse_cancel _ _ _ _ _ _ q468 (Oom.L (L2 c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q476 := Oom.fuse_pos _ _ _ _ _ _ q475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q473)
                                            have q477 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (boost c * m))
                                            have q478 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q479 := Oom.fuse_right _ _ _ _ _ _ q478 q209 (Int.ofNat 100000) (Int.negSucc 99999) rfl
                                            have q480 := Oom.fuse_left _ _ _ _ _ _ q479 (Oom.L (boost c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q408 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q483 := Oom.eq_le (boost c) _ (@Eq.refl ℕ (c.r ^ shield 100000))
                                            have q484 := Oom.fuse_right _ _ _ _ _ _ q177 q209 (Int.ofNat 100000) (Int.negSucc 99999) rfl
                                            let q485 := Oom.L (c.r ^ shield 100000)
                                            have q486 := Oom.fuse_left _ _ _ _ _ _ q484 q485 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 (Oom.L (boost c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q489 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 100000)) _ (shield_eq 100000) (@Eq.refl Bool true)
                                            have q490 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100000)
                                            have q491 := Oom.fuse_right _ _ _ _ _ _ q490 q209 (Int.ofNat 100000) (Int.negSucc 0) rfl
                                            have q492 := Oom.fuse_left _ _ _ _ _ _ q491 q306 (Int.ofNat 100000) (Int.ofNat 1) rfl
                                            have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q485 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q495 := Oom.fuse_neg _ _ _ _ _ _ q494 rfl rfl rfl false false q450
                                            have q496 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000) (Int.ofNat 1)
                                            have q497 := Oom.fuse_right _ _ _ _ _ _ q496 q139 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999) rfl
                                            have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q209 (Int.negSucc 99999) (Int.ofNat 1) rfl
                                            have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q500 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000) (Int.ofNat 100000000000000000000000000000000000000000000000000000000001)
                                            have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q139 (Int.negSucc 99999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q502 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000)
                                            have q503 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q502
                                            have q504 := Oom.fuse_pos _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q456
                                            have q505 := Oom.fuse_pos _ _ _ _ _ _ q499 rfl rfl rfl true _ q504 q462
                                            have q506 := Oom.fuse_cancel _ _ _ _ _ _ q484 q485 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q508 := Oom.fuse_neg _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q505
                                            have q509 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q485 (Oom.dot (Int.ofNat 100000) q306 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q485 Oom.dotZ))) _ q489 q495 q508
                                            have q510 := Oom.fuse_cancel _ _ _ _ _ _ q9 q209 (Int.negSucc 99999) (Int.ofNat 100000) rfl
                                            have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q485 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q513 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q509)
                                            have q514 := Oom.fuse_neg _ _ _ _ _ _ q488 rfl rfl rfl false false q513
                                            have q515 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (boost c)) (Oom.dot (Int.ofNat 1) q485 Oom.dotZ)))) _
                                              (Oom.Laws.L_leRow _ _ q483) q514
                                            have q516 := Oom.fuse_cancel _ _ _ _ _ _ q510 (Oom.L (boost c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q518 := Oom.fuse_pos _ _ _ _ _ _ q517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q515)
                                            have q519 := Oom.fuse_neg _ _ _ _ _ _ q482 rfl rfl rfl false false q518
                                            have q520 := Oom.fuse_left _ _ _ _ _ _ q496 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q521 := Oom.fuse_right _ _ _ _ _ _ q520 q139 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999) rfl
                                            have q522 := Oom.fuse_cancel _ _ _ _ _ _ q521 q209 (Int.negSucc 99999) (Int.ofNat 1) rfl
                                            have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q524 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000) (Int.ofNat 1)
                                            have q525 := Oom.fuse_left _ _ _ _ _ _ q524 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q139 (Int.negSucc 99999999999999999999999) (Int.ofNat 1) rfl
                                            have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                              (Int.negSucc 100000000000000000000000000000000000000000000000000000000000) rfl
                                            have q528 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000)
                                            have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q530 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999999999999999)
                                            have q531 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.negSucc 100000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) q530
                                            have q532 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _
                                              (Oom.Laws.L_base m))
                                            have q533 := Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ q532 q456
                                            have q534 := Oom.fuse_pos _ _ _ _ _ _ q523 rfl rfl rfl true _ q533 q462
                                            have q535 := Oom.fuse_right _ _ _ _ _ _ q413 q209 (Int.ofNat 100000) (Int.negSucc 99999) rfl
                                            have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q538 := Oom.fuse_neg _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q534
                                            have q539 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q408 (Oom.dot (Int.ofNat 1) (Oom.L (boost c)) (Oom.dot (Int.ofNat 1)
                                              (Oom.L m) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q408 Oom.dotZ))) _ (And.left q477) q519 q538
                                            have q540 := Oom.fuse_pos _ _ _ _ _ _ q423 rfl rfl rfl true _ q476 (Oom.FM.Forward.toHolds _ _ q539)
                                            have q541 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl false false q540
                                            have q542 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000100000) (Int.ofNat 1)
                                            have q543 := Oom.fuse_left _ _ _ _ _ _ q542 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q544 := Oom.fuse_right _ _ _ _ _ _ q543 q139 (Int.negSucc 999999999999999999) (Int.negSucc 1000099999999999999999999999) rfl
                                            have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 q209 (Int.negSucc 1000099999) (Int.ofNat 1) rfl
                                            have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q547 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000100000000000000000000000) (Int.ofNat 1)
                                            have q548 := Oom.fuse_left _ _ _ _ _ _ q547 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q139 (Int.negSucc 1000099999999999999999999999) (Int.ofNat 1) rfl
                                            have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                              (Int.negSucc 1000100000000000000000000000000000000000000000000000000000000000) rfl
                                            have q551 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000100000000000000000000000000000000000000000000000000000000000)
                                            have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q553 := @Eq.refl ℤ (Int.negSucc 1000099999999999999999999999999999999999999999999999999999999999)
                                            have q554 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 1000100000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) q553
                                            have q555 := Oom.fuse_pos _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _
                                              (Oom.Laws.L_base m))
                                            have q556 := Oom.fuse_pos _ _ _ _ _ _ q550 rfl rfl rfl true _ q555 q456
                                            have q557 := Oom.fuse_pos _ _ _ _ _ _ q546 rfl rfl rfl true _ q556 q462
                                            have q558 := Oom.fuse_cancel _ _ _ _ _ _ q414 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q560 := Oom.fuse_neg _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q557
                                            let q562 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) q370)
                                            have q568 := Oom.fuse_right _ _ _ _ _ _ q9 q336 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q569 := Oom.fuse_left _ _ _ _ _ _ q568 (Oom.L (z + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q573 := Oom.fuse_left _ _ _ _ _ _ q568 q391 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q579 := fun (q561 : Oom.Miss true q562 → False) (q563 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L
                                              (z + 1)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q391 Oom.dotZ))) → False) (q564 : Oom.Miss true q371)
                                              (q565 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q391 q370))) => have q577 := (fun (q567 : Oom.Holds true q562) =>
                                              have q572 := (Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl false _ q564 q567 :); have q576 := (Oom.fuse_pos _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) false _ q565 q567 :); (q563 q572 q576 :) :); (Oom.pivot _ _ (fun (q566 : Oom.Miss true q562) => q561 q566) q577 :)
                                            have q583 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                            have q585 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (z + 1)))
                                            let q591 := Oom.dot (Int.ofNat 1) q17 Oom.dotZ
                                            let q592 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q139 (Oom.dot (Int.negSucc 0) (Oom.L m) q591))
                                            have q601 := Oom.fuse_nil (Int.ofNat 500000000) (Int.ofNat 3000000000000000000000000000) (Int.ofNat 500000000)
                                            have q602 := Oom.fuse_right _ _ _ _ _ _ q601 q17 (Int.ofNat 1) (Int.ofNat 6000000000000000000) rfl
                                            have q603 := Oom.fuse_right _ _ _ _ _ _ q602 (Oom.L m) (Int.negSucc 0) (Int.negSucc 5999999999999999999) rfl
                                            have q604 := Oom.fuse_cancel _ _ _ _ _ _ q603 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 500000000) rfl
                                            have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q607 := Oom.fuse_nil (Int.ofNat 500000000) (Int.ofNat 1999900000000000000000000000) (Int.ofNat 500000000)
                                            have q608 := Oom.fuse_both _ _ _ _ _ _ q607 q17 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 3999799999999999999) rfl
                                            have q609 := Oom.fuse_both _ _ _ _ _ _ q608 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 3999799999999999998) rfl
                                            have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q139 (Int.negSucc 1999899999999999999999999999) (Int.ofNat 500000000) rfl
                                            have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                            have q613 := Oom.fuse_both _ _ _ _ _ _ q601 q17 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5999999999999999999) rfl
                                            have q614 := Oom.fuse_left _ _ _ _ _ _ q613 (Oom.L z) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q615 := Oom.fuse_right _ _ _ _ _ _ q614 (Oom.L m) (Int.negSucc 0) (Int.negSucc 5999999999999999999) rfl
                                            have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                            have q619 := Oom.fuse_left _ _ _ _ _ _ q601 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q620 := Oom.fuse_both _ _ _ _ _ _ q619 q17 (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5999999999999999999) rfl
                                            have q621 := Oom.fuse_right _ _ _ _ _ _ q620 (Oom.L m) (Int.negSucc 0) (Int.negSucc 5999999999999999999) rfl
                                            have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 500000000) rfl
                                            have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                            have q627 := fun (q590 : Oom.Miss false q592 → False) (q593 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 2999999999999999999999999999) q139 Oom.dotZ)) → Oom.Miss false q21 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                              (Int.negSucc 1999899999999999999999999999) q139 q104)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q42)) → Oom.Miss true (Oom.dot
                                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q22)) → False) (q594 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999999)
                                              (Oom.L m) q45))) (q595 : Oom.Miss false q21) (q596 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 3999799999999999998) (Oom.L m) q51))) (q597 : Oom.Miss true (Oom.dot
                                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999999) (Oom.L m) (Oom.dot (Int.ofNat 1) (Oom.L z) q47)))) (q598 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                              (Int.negSucc 5999999999999999999) (Oom.L m) q49))) => have q625 := (fun (q600 : Oom.Holds false q592) => have q606 := (Oom.fuse_pos _ _ _ _ _ _ q605 rfl rfl rfl false _ q594 q600 :);
                                              have q612 := (Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl true _ q596 q600 :); have q618 := (Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl true _ q597 q600 :);
                                              have q624 := (Oom.fuse_pos _ _ _ _ _ _ q623 rfl rfl rfl true _ q598 q600 :); (q593 q606 q595 q612 q618 q624 :) :); (Oom.pivot _ _ (fun (q599 : Oom.Miss false q592) => q590 q599) q625 :)
                                            let q629 := Oom.L (z + m)
                                            let q630 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ))
                                            let q632 := Oom.dot (Int.ofNat 500000000) q139 q591
                                            have q636 := Oom.fuse_left _ _ _ _ _ _ q9 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q637 := Oom.fuse_right _ _ _ _ _ _ q636 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q638 := Oom.fuse_left _ _ _ _ _ _ q637 q139 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                            have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 q629 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q640 := Oom.fuse_both _ _ _ _ _ _ q639 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q644 := fun (q628 : Oom.Miss false q630 → False) (q631 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q629 q632)) → False) (q633 : Oom.Miss false q592) =>
                                              have q642 := (fun (q635 : Oom.Holds false q630) => have q641 := (Oom.fuse_pos _ _ _ _ _ _ q640 rfl rfl rfl false _ q633 q635 :); (q631 q641 :) :);
                                              (Oom.pivot _ _ (fun (q634 : Oom.Miss false q630) => q628 q634) q642 :)
                                            have q645 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
                                            let q647 := Oom.L (c.r0 ^ shield 500000000 * q2)
                                            let q648 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q647 q632)
                                            have q653 := Oom.fuse_right _ _ _ _ _ _ q9 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q654 := Oom.fuse_right _ _ _ _ _ _ q653 q139 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                            have q655 := Oom.fuse_left _ _ _ _ _ _ q654 q629 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 q647 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q661 := fun (q646 : Oom.Miss false q648 → False) (q649 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q647 (Oom.dot (Int.negSucc 0) q629 Oom.dotZ))) → False)
                                              (q650 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q629 q632))) => have q659 := (fun (q652 : Oom.Holds false q648) =>
                                              have q658 := (Oom.fuse_pos _ _ _ _ _ _ q657 rfl rfl rfl false _ q650 q652 :); (q649 q658 :) :); (Oom.pivot _ _ (fun (q651 : Oom.Miss false q648) => q646 q651) q659 :)
                                            have q662 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000 * q2))
                                            have q663 := Oom.fuse_cancel _ _ _ _ _ _ q177 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q664 := Oom.fuse_right _ _ _ _ _ _ q663 q139 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                            let q665 := Oom.L (c.r0 ^ shield 500000000)
                                            have q666 := Oom.fuse_left _ _ _ _ _ _ q664 q665 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q647 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q669 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 500000000)) _ (shield_eq 500000000) (@Eq.refl Bool true)
                                            have q670 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500000000)
                                            have q671 := Oom.fuse_right _ _ _ _ _ _ q670 q139 (Int.ofNat 500000000) (Int.negSucc 0) rfl
                                            have q672 := Oom.fuse_left _ _ _ _ _ _ q671 (Oom.L c.r0) (Int.ofNat 500000000) (Int.ofNat 1) rfl
                                            have q673 := Oom.fuse_cancel _ _ _ _ _ _ q672 q665 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q674 := Oom.fuse_both _ _ _ _ _ _ q673 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q675 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                            have q676 := Oom.fuse_right _ _ _ _ _ _ q177 q139 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q677 := Oom.fuse_left _ _ _ _ _ _ q676 (Oom.L (2 ^ c.R0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q680 := Oom.fuse_cancel _ _ _ _ _ _ q9 q139 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q681 := Oom.fuse_cancel _ _ _ _ _ _ q680 (Oom.L (2 ^ c.R0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q683 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q139 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                              (2 ^ c.R0)))
                                            have q684 := Oom.fuse_pos _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q683
                                            have q685 := Oom.fuse_neg _ _ _ _ _ _ q679 rfl rfl rfl false false q684
                                            have q686 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ)))) _ q675 q685
                                            have q687 := Oom.fuse_cancel _ _ _ _ _ _ q680 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q689 := Oom.fuse_pos _ _ _ _ _ _ q688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q686)
                                            have q690 := Oom.fuse_neg _ _ _ _ _ _ q674 rfl rfl rfl false false q689
                                            have q691 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 500000000000000000000000000000000000000000001)
                                            have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q139 (Int.negSucc 499999999) (Int.ofNat 1) rfl
                                            have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                            have q694 := Oom.fuse_pos _ _ _ _ _ _ q693 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q456
                                            have q695 := Oom.fuse_right _ _ _ _ _ _ q177 q139 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                            have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 q665 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                            have q698 := Oom.fuse_neg _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q694
                                            have q699 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 (Oom.dot (Int.ofNat 500000000) (Oom.L c.r0) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 Oom.dotZ))) _ q669 q690 q698
                                            have q700 := Oom.fuse_cancel _ _ _ _ _ _ q9 q139 (Int.negSucc 499999999) (Int.ofNat 500000000) rfl
                                            have q701 := Oom.fuse_cancel _ _ _ _ _ _ q700 q665 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                            have q703 := Oom.fuse_pos _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q699)
                                            have q704 := Oom.fuse_neg _ _ _ _ _ _ q668 rfl rfl rfl false false q703
                                            have q705 := Oom.fuse_right _ _ _ _ _ _ q177 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q706 := Oom.fuse_right _ _ _ _ _ _ q705 q139 (Int.ofNat 500000000) (Int.negSucc 499999999) rfl
                                            have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q647 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q709 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000) (Int.ofNat 1)
                                            have q710 := Oom.fuse_left _ _ _ _ _ _ q709 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 q139 (Int.negSucc 499999999) (Int.ofNat 1) rfl
                                            have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000000000000000000000000000000) rfl
                                            have q713 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000)
                                            have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q716 := Oom.fuse_pos _ _ _ _ _ _ q715 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base b))
                                            have q717 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                            have q718 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) q717
                                            have q719 := Oom.fuse_right _ _ _ _ _ _ q9 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 500000000000000000000000000000000000000000000) rfl
                                            have q722 := Oom.fuse_pos _ _ _ _ _ _ q721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q716 q718
                                            have q723 := Oom.fuse_pos _ _ _ _ _ _ q712 rfl rfl rfl true _ q722 q456
                                            have q724 := Oom.fuse_neg _ _ _ _ _ _ q708 rfl rfl rfl false false q723
                                            have q725 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q647 (Oom.dot (Int.ofNat 1) q665 q591)))) (Oom.Miss false (Oom.dot
                                              (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q647 Oom.dotZ))) _ (And.left q662) q704 q724
                                            have q728 := fun (q726 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q647 (Oom.dot (Int.negSucc 0) q629 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ le
                                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q629 q647 _ _ rfl) q726)
                                            have q729 := Oom.combine _ _ _ q644 q645 (Oom.combine _ _ _ q661 q725 q728)
                                            let q732 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) (Oom.dot (Int.negSucc 3999799999999999999) (Oom.L z) q51))
                                            have q745 := Oom.fuse_both _ _ _ _ _ _ q68 q17 (Int.ofNat 6000000000000000000) (Int.ofNat 3999799999999999999) (Int.ofNat 23998800000000000000000000000000000000) rfl
                                            have q746 := Oom.fuse_right _ _ _ _ _ _ q745 (Oom.L z) (Int.negSucc 3999799999999999999) (Int.negSucc 23998799999999999999999999999999999999) rfl
                                            have q747 := Oom.fuse_cancel _ _ _ _ _ _ q746 (Oom.L m) (Int.negSucc 5999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q748 := Oom.fuse_both _ _ _ _ _ _ q747 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 5999999999999999999) (@Eq.refl ℤ (Int.ofNat 5999999999999999999))
                                            have q750 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3999799999999999999) (Int.ofNat 3999800000000000000)
                                            have q751 := Oom.fuse_both _ _ _ _ _ _ q750 q17 (Int.ofNat 3999799999999999999) (Int.ofNat 3999799999999999999) (Int.ofNat 3999799999999999999) rfl
                                            have q752 := Oom.fuse_right _ _ _ _ _ _ q751 (Oom.L z) (Int.negSucc 3999799999999999999) (Int.negSucc 3999799999999999998) rfl
                                            have q753 := Oom.fuse_cancel _ _ _ _ _ _ q752 (Oom.L m) (Int.negSucc 3999799999999999998) (Int.ofNat 1) rfl
                                            have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q756 := Oom.fuse_both _ _ _ _ _ _ q68 q17 (Int.ofNat 5999999999999999999) (Int.ofNat 3999799999999999999) (Int.ofNat 23998799999999999999999999999999999999) rfl
                                            have q757 := Oom.fuse_both _ _ _ _ _ _ q756 (Oom.L z) (Int.ofNat 1) (Int.negSucc 3999799999999999999) (Int.negSucc 23998799999999999999999999999999999998) rfl
                                            have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 (Oom.L m) (Int.negSucc 5999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 6000000000000000002) (@Eq.refl ℤ (Int.ofNat 6000000000000000002))
                                            have q761 := Oom.fuse_both _ _ _ _ _ _ q69 q17 (Int.ofNat 5999999999999999999) (Int.ofNat 3999799999999999999) (Int.ofNat 23998799999999999999999999999999999999) rfl
                                            have q762 := Oom.fuse_right _ _ _ _ _ _ q761 (Oom.L z) (Int.negSucc 3999799999999999999) (Int.negSucc 23998799999999999999999999999999999999) rfl
                                            have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 (Oom.L m) (Int.negSucc 5999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 6000000000000000002) (@Eq.refl ℤ (Int.ofNat 6000000000000000002))
                                            have q767 := fun (q731 : Oom.Miss false q46 → Oom.Miss false q21 → Oom.Miss true q732 → Oom.Miss true q48 → Oom.Miss true q50 → False) (q733 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                              (Oom.dot (Int.negSucc 5999999999999999999) (Oom.L m) q45)) → Oom.Miss false q21 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 3999799999999999998)
                                              (Oom.L m) q51)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999999) (Oom.L m) (Oom.dot (Int.ofNat 1) (Oom.L z) q47))) → Oom.Miss true (Oom.dot
                                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 5999999999999999999) (Oom.L m) q49)) → False) (q734 : Oom.Miss false q46) (q735 : Oom.Miss false q21) (q736 : Oom.Miss true q48)
                                              (q737 : Oom.Miss true q50) (q738 : Oom.Miss true (Oom.dot (Int.ofNat 5999999999999999999) Oom.dotU (Oom.dot (Int.negSucc 23998799999999999999999999999999999999) (Oom.L z) (Oom.dot
                                              (Int.ofNat 23998800000000000000000000000000000000) q17 Oom.dotZ)))) (q739 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 3999799999999999998) (Oom.L z) q51)))
                                              (q740 : Oom.Miss true (Oom.dot (Int.ofNat 6000000000000000002) Oom.dotU (Oom.dot (Int.negSucc 23998799999999999999999999999999999998) (Oom.L z) (Oom.dot
                                              (Int.ofNat 23998799999999999999999999999999999999) q17 Oom.dotZ)))) (q741 : Oom.Miss true (Oom.dot (Int.ofNat 6000000000000000002) Oom.dotU (Oom.dot
                                              (Int.negSucc 23998799999999999999999999999999999999) (Oom.L z) (Oom.dot (Int.ofNat 23998799999999999999999999999999999999) q17 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) => have q743 := (fun
                                              (q742 : Oom.Miss true q732) => q731 q734 q735 q742 q736 q737 :); have q766 := (fun (q744 : Oom.Holds true q732) => have q749 := (Oom.fuse_pos _ _ _ _ _ _ q748 rfl rfl rfl false _ q738 q744 :);
                                              have q755 := (Oom.fuse_pos _ _ _ _ _ _ q754 rfl rfl rfl true _ q739 q744 :); have q760 := (Oom.fuse_pos _ _ _ _ _ _ q759 rfl rfl rfl true _ q740 q744 :);
                                              have q765 := (Oom.fuse_pos _ _ _ _ _ _ q764 rfl rfl rfl true _ q741 q744 :); (q733 q749 q735 q755 q760 q765 :) :); (Oom.pivot _ _ q743 q766 :)
                                            let q769 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 500000000) q139 (Oom.dot (Int.negSucc 0) (Oom.L z) q591))
                                            have q778 := Oom.fuse_right _ _ _ _ _ _ q602 (Oom.L z) (Int.negSucc 0) (Int.negSucc 5999999999999999999) rfl
                                            have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 500000000) rfl
                                            have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 499999999))
                                            have q782 := Oom.fuse_right _ _ _ _ _ _ q608 (Oom.L z) (Int.negSucc 0) (Int.negSucc 3999799999999999999) rfl
                                            have q783 := Oom.fuse_left _ _ _ _ _ _ q782 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q139 (Int.negSucc 1999899999999999999999999999) (Int.ofNat 500000000) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 500000000))
                                            have q787 := Oom.fuse_both _ _ _ _ _ _ q613 (Oom.L z) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 5999999999999999998) rfl
                                            have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 500000000) rfl
                                            have q789 := Oom.fuse_both _ _ _ _ _ _ q788 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                            have q791 := Oom.fuse_right _ _ _ _ _ _ q620 (Oom.L z) (Int.negSucc 0) (Int.negSucc 5999999999999999999) rfl
                                            have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q139 (Int.negSucc 2999999999999999999999999999) (Int.ofNat 500000000) rfl
                                            have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 1000000000))
                                            have q797 := fun (q768 : Oom.Miss false q769 → False) (q770 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                              (Int.negSucc 2999999999999999999999999999) q139 Oom.dotZ)) → Oom.Miss false q21 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                              (Int.negSucc 1999899999999999999999999999) q139 q104)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q42)) → Oom.Miss true (Oom.dot
                                              (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 2999999999999999999999999999) q139 q22)) → False) (q771 : Oom.Miss false q46) (q772 : Oom.Miss false q21) (q773 : Oom.Miss true q732)
                                              (q774 : Oom.Miss true q48) (q775 : Oom.Miss true q50) => have q795 := (fun (q777 : Oom.Holds false q769) => have q781 := (Oom.fuse_pos _ _ _ _ _ _ q780 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) false _ q771 q777 :); have q786 := (Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl true _ q773 q777 :); have q790 := (Oom.fuse_pos _ _ _ _ _ _ q789 (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q774 q777 :); have q794 := (Oom.fuse_pos _ _ _ _ _ _ q793 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q775 q777 :);
                                              (q770 q781 q772 q786 q790 q794 :) :); (Oom.pivot _ _ (fun (q776 : Oom.Miss false q769) => q768 q776) q795 :)
                                            let q799 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) (Oom.L z) Oom.dotZ))
                                            have q804 := Oom.fuse_right _ _ _ _ _ _ q636 (Oom.L z) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q805 := Oom.fuse_left _ _ _ _ _ _ q804 q139 (Int.ofNat 500000000) (Int.ofNat 500000000) rfl
                                            have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 q629 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q811 := fun (q798 : Oom.Miss false q799 → False) (q800 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q629 q632)) → False) (q801 : Oom.Miss false q769) =>
                                              have q809 := (fun (q803 : Oom.Holds false q799) => have q808 := (Oom.fuse_pos _ _ _ _ _ _ q807 rfl rfl rfl false _ q801 q803 :); (q800 q808 :) :);
                                              (Oom.pivot _ _ (fun (q802 : Oom.Miss false q799) => q798 q802) q809 :)
                                            have q812 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (z + m)))
                                            have q813 := Oom.combine _ _ _ q811 q812 (Oom.combine _ _ _ q661 q725 q728)
                                            have q816 := fun (q1 : Nat.lt (H2 c * q2) q3) => have q582 := (fun (q580 : Oom.Miss true q562) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                              (@Oom.Order.step _ _ q336 _ _ q370 rfl) q580) :); have q584 := (Oom.combine _ _ _ q406 (Oom.FM.Forward.lift2 _ _ _ q412 q541 q560) (Oom.combine _ _ _ q579 q582 q583) :);
                                              have q586 := (Oom.combine _ _ _ q367 q368 (Oom.combine _ _ _ q389 q584 q585) :); have q587 := (Oom.combine _ _ _ q293 (Oom.FM.Forward.lift1 _ _ q298 q334) q586 :);
                                              have q588 := (Oom.combine _ _ _ q245 (Oom.FM.Forward.lift1 _ _ q248 q258) q587 :); have q589 := (Oom.combine _ _ _ q172 (Oom.FM.Forward.lift1 _ _ q176 q207) q588 :);
                                              have q730 := (Oom.combine _ _ _ q137 q589 (Oom.combine _ _ _ q627 q729 q588) :); have q814 := (Oom.combine _ _ _ q767 (Oom.combine _ _ _ q797 q813 q588) (Oom.combine _ _ _ q627 q729 q588) :);
                                              have q815 := (Oom.combine _ _ _ q39 q40 (Oom.combine _ _ _ q102 q730 q814) :); (Oom.combine _ _ _ q14 q15 q815 :)
                                            exact Nat.le_of_not_gt q816))
  simpa [← ite_and, Bool.forall_bool, and_comm, and_left_comm, and_assoc]
    using h₀.trans (r := z) h₁ (by omega)

end Twin

end OAI.NumberTheory.HeckeWeil.Flats.Speed
