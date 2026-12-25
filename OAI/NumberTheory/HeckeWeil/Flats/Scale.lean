-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Oom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

scoped notation "⌜" n "⌝" => shield n

local notation "gap" => ⌜1000000000000000000⌝

structure Scale where
  k : ℕ
  M : ℕ
  R0 : ℕ
  R : ℕ
  dS : ℕ
  S : ℕ
  dp : ℕ
  dJ : ℕ
  dH : ℕ
  dT : ℕ
  r0 : ℕ
  r : ℕ
  s : ℕ
  p : ℕ
  J : ℕ
  H : ℕ
  T : ℕ
  h : ℕ
  P : ℕ
  E : ℕ
  q : ℕ
  k_upper : k ≤ M
  k_lower : k ≥ 1
  M_lower : M ≥ gap
  R0_lower : R0 ≥ gap * M
  R_lower : R ≥ gap * R0
  dS_lower : dS ≥ gap * R
  S_eq : S = 2 ^ dS
  S_lower : S ≥ gap * dS
  dp_eq : dp = M * S
  dp_lower : dp ≥ gap * S
  dJ_eq : dJ = S ^ 2
  dJ_lower : dJ ≥ gap * dp
  dH_eq : dH = 10 * dJ
  dT_eq : dT = S ^ 4
  dT_lower : dT ≥ gap * dJ
  r0_eq : r0 = 2 ^ R0
  r_eq : r = 2 ^ R
  s_eq : s = 2 ^ S
  p_eq : p = 2 ^ dp
  J_eq : J = 2 ^ dJ
  H_eq : H = 2 ^ dH
  T_eq : T = 2 ^ dT
  h_eq : h = p ^ ⌜10000⌝
  h_lower : h ≥ gap * dT
  P_eq : P = 2 ^ h * h / s ^ 4
  E_eq : E = T * P
  q_eq : q = H / p ^ 20

namespace Scale


variable (c : Scale)
theorem M_upper : c.M ≤ 2 ^ c.M := Nat.lt_two_pow_self.le
theorem R0_upper : c.R0 ≤ 2 ^ c.R0 := Nat.lt_two_pow_self.le
theorem R_upper : c.R ≤ 2 ^ c.R := Nat.lt_two_pow_self.le
theorem dS_upper : c.dS ≤ 2 ^ c.dS := Nat.lt_two_pow_self.le

open Filter

def Large (k : ℕ) (P : Scale → Prop) : Prop :=
  ∀ᶠ M in atTop, ∀ᶠ R0 in atTop, ∀ᶠ R in atTop, ∀ᶠ dS in atTop,
  ∀ c : Scale, c.k = k → c.M = M → c.R0 = R0 → c.R = R → c.dS = dS → P c

namespace Large

variable {k : ℕ} {P Q : Scale → Prop}

theorem mono (h : Large k P) (f : ∀ c : Scale, c.k = k → P c → Q c) : Large k Q :=
  Eventually.mono h fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h c e u v w x =>
    f c e (h c e u v w x)

theorem and (h : Large k P) (j : Large k Q) : Large k fun c => P c ∧ Q c := by
  unfold Large at *
  filter_upwards [h, j] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b c e u v w x
  exact ⟨a c e u v w x, b c e u v w x⟩

private theorem square (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ => rw [pow_succ 2]; nlinarith

set_option maxHeartbeats 4000000 in
theorem exists_scale (h : Large k Q) (kpos : 1 ≤ k) : ∃ c : Scale, c.k = k ∧ Q c := by
  unfold Large at h
  obtain ⟨M, h, hk, hm⟩ := (h.and ((eventually_ge_atTop k).and
    (eventually_ge_atTop (2 * gap)))).exists
  have hm' : gap ≤ M := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                            have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q8 := fun (q6 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L M) (Oom.dot (Int.negSucc 0) (Oom.L (2 * shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ hm
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q6)
                            have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                            have q10 := Oom.fuse_right _ _ _ _ _ _ q9 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q11 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q14 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q18 := Oom.fuse_neg _ _ _ _ _ _ q17 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q2 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                              (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 rfl)))
                            have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                            have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q22 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 rfl))
                            have q23 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                              (shield 1000000000000000000)) Oom.dotZ)))) _ q22
                            have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                            have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                            have q27 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                            have q28 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q27
                            have q29 := Oom.fuse_pos _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q28
                            have q30 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                              (shield 1000000000000000000)) Oom.dotZ)))) _ q29
                            have q31 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot (Int.negSucc 0) (Oom.L
                              (shield 1000000000000000000)) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                              (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) _ (@Oom.Laws.L_mulRow_lo _ _ _ rfl) q18 q23 q30
                            have q32 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q34 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q31)
                            have q35 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q34
                            have q36 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q8 q35)
                            have q37 := Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q36
                            have q38 := fun (q1 : Nat.lt M (shield 1000000000000000000)) => And.left (Oom.Laws.L_ltRow _ _ q1) q37
                            exact Nat.le_of_not_gt q38)
  obtain ⟨R0, h, ha⟩ := (h.and (eventually_ge_atTop (gap * M))).exists
  obtain ⟨R, h, hb⟩ := (h.and (eventually_ge_atTop (gap * R0))).exists
  obtain ⟨dS, hQ, hc⟩ := (h.and (eventually_ge_atTop (gap * R))).exists
  let S := 2 ^ dS
  let dp := M * S
  let dJ := S ^ 2
  let dH := 10 * dJ
  let dT := S ^ 4
  let r0 := 2 ^ R0
  let r := 2 ^ R
  let s := 2 ^ S
  let p := 2 ^ dp
  let J := 2 ^ dJ
  let H := 2 ^ dH
  let T := 2 ^ dT
  let h := p ^ ⌜10000⌝
  let P := 2 ^ h * h / s ^ 4
  let E := T * P
  let q := H / p ^ 20
  have Mu : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have Sq : dS ^ 2 ≤ S := square _ (by (set_option backward.isDefEq.respectTransparency false in
                                        have qq2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 235)
                                        have qq3 := Oom.fuse_cancel _ _ _ _ _ _ qq2 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq4 := Oom.fuse_both _ _ _ _ _ _ qq3 Oom.dotU (Int.ofNat 2) (Int.negSucc 236) (Int.negSucc 0) rfl
                                        have qq8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                        have qq9 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.L dS) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq10 := Oom.fuse_cancel _ _ _ _ _ _ qq9 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have qq11 := Oom.fuse_both _ _ _ _ _ _ qq10 Oom.dotU (Int.ofNat 0) (Int.negSucc 236) (Int.ofNat 237) rfl
                                        have qq12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                        have qq13 := Oom.fuse_cancel _ _ _ _ _ _ qq12 (Oom.L dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq14 := Oom.fuse_both _ _ _ _ _ _ qq13 Oom.dotU (Int.ofNat 237) (Int.negSucc 236) (Int.ofNat 0) rfl
                                        let qq16 := Oom.L (shield 1000000000000000000 * R)
                                        have qq18 := fun (qq15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L dS) (Oom.dot (Int.negSucc 0) qq16 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ hc
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq16 _ _ _ rfl) qq15)
                                        have qq23 := fun (qq19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq16 (Oom.dot (Int.negSucc 0) (Oom.L R) (Oom.dot (Int.negSucc 0) (Oom.L
                                          (shield 1000000000000000000)) Oom.dotZ))))) (qq20 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (qq21 : Oom.Miss false
                                          (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L R) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq16 _ _ _
                                          (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq19) qq20 qq21
                                        have qq24 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq25 := Oom.fuse_left _ _ _ _ _ _ qq24 (Oom.L R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq26 := Oom.fuse_cancel _ _ _ _ _ _ qq25 qq16 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have qq27 := Oom.fuse_both _ _ _ _ _ _ qq26 Oom.dotU (Int.ofNat 0) (Int.negSucc 236) (Int.ofNat 237) (@Eq.refl ℤ (Int.ofNat 237))
                                        have qq28 := Oom.fuse_cancel _ _ _ _ _ _ qq12 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq29 := Oom.fuse_both _ _ _ _ _ _ qq28 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                        have qq30 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                        have qq31 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq30
                                        have qq32 := Oom.fuse_pos _ _ _ _ _ _ qq29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq31
                                        let qq34 := Oom.L (shield 1000000000000000000 * R0)
                                        have qq36 := fun (qq33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L R) (Oom.dot (Int.negSucc 0) qq34 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ hb
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq34 _ _ _ rfl) qq33)
                                        have qq41 := fun (qq37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq34 (Oom.dot (Int.negSucc 0) (Oom.L R0) (Oom.dot (Int.negSucc 0) (Oom.L
                                          (shield 1000000000000000000)) Oom.dotZ))))) (qq38 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (qq39 : Oom.Miss false
                                          (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L R0) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq34 _ _ _
                                          (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq37) qq38 qq39
                                        let qq43 := Oom.L (shield 1000000000000000000 * M)
                                        have qq45 := fun (qq42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L R0) (Oom.dot (Int.negSucc 0) qq43 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ha
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq43 _ _ _ rfl) qq42)
                                        have qq50 := fun (qq46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq43 (Oom.dot (Int.negSucc 0) (Oom.L M) (Oom.dot (Int.negSucc 0) (Oom.L
                                          (shield 1000000000000000000)) Oom.dotZ))))) (qq47 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (qq48 : Oom.Miss false
                                          (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L M) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq43 _ _ _
                                          (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq46) qq47 qq48
                                        have qq53 := fun (qq51 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L M) (Oom.dot (Int.negSucc 0) (Oom.L (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                          Oom.Laws.L_leRow _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq51)
                                        have qq54 := Oom.fuse_left _ _ _ _ _ _ qq12 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq55 := Oom.fuse_cancel _ _ _ _ _ _ qq54 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq56 := Oom.fuse_both _ _ _ _ _ _ qq55 Oom.dotU (Int.ofNat 60) (Int.negSucc 0) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                        have qq57 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                        have qq58 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)) qq57
                                        have qq59 := Oom.fuse_pos _ _ _ _ _ _ qq56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq32 qq58
                                        have qq60 := Oom.fuse_left _ _ _ _ _ _ qq24 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq61 := Oom.fuse_cancel _ _ _ _ _ _ qq60 (Oom.L (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have qq62 := Oom.fuse_both _ _ _ _ _ _ qq61 Oom.dotU (Int.ofNat 0) (Int.negSucc 59) (Int.ofNat 60) (@Eq.refl ℤ (Int.ofNat 60))
                                        have qq63 := Oom.fuse_neg _ _ _ _ _ _ qq62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq59
                                        have qq64 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                        have qq65 := Oom.fuse_cancel _ _ _ _ _ _ qq64 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq66 := Oom.fuse_both _ _ _ _ _ _ qq65 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq67 := Oom.fuse_pos _ _ _ _ _ _ qq66 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq58
                                        have qq68 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) Oom.dotZ))) _ qq67
                                        have qq69 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                        have qq70 := Oom.fuse_cancel _ _ _ _ _ _ qq69 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq71 := Oom.fuse_both _ _ _ _ _ _ qq70 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                        have qq72 := Oom.fuse_pos _ _ _ _ _ _ qq71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq31
                                        have qq73 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) Oom.dotZ))) _ qq72
                                        have qq74 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot
                                          (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (Oom.Miss false (Oom.dot
                                          (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) _ (@Oom.Laws.L_mulRow_lo _ _ _ rfl) qq63 qq68 qq73
                                        have qq75 := Oom.fuse_cancel _ _ _ _ _ _ qq12 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq76 := Oom.fuse_both _ _ _ _ _ _ qq75 Oom.dotU (Int.ofNat 60) (Int.negSucc 59) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                        have qq77 := Oom.fuse_pos _ _ _ _ _ _ qq76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq74)
                                        have qq78 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq79 := Oom.fuse_cancel _ _ _ _ _ _ qq78 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have qq80 := Oom.fuse_both _ _ _ _ _ _ qq79 Oom.dotU (Int.ofNat 0) (Int.negSucc 59) (Int.ofNat 60) (@Eq.refl ℤ (Int.ofNat 60))
                                        have qq81 := Oom.fuse_neg _ _ _ _ _ _ qq80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq77
                                        have qq82 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq53 qq81)
                                        have qq83 := Oom.fuse_cancel _ _ _ _ _ _ qq54 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq84 := Oom.fuse_both _ _ _ _ _ _ qq83 Oom.dotU (Int.ofNat 119) (Int.negSucc 59) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                        have qq85 := Oom.fuse_pos _ _ _ _ _ _ qq84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq32 qq82
                                        have qq86 := Oom.fuse_left _ _ _ _ _ _ qq24 (Oom.L M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq87 := Oom.fuse_cancel _ _ _ _ _ _ qq86 qq43 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have qq88 := Oom.fuse_both _ _ _ _ _ _ qq87 Oom.dotU (Int.ofNat 0) (Int.negSucc 118) (Int.ofNat 119) (@Eq.refl ℤ (Int.ofNat 119))
                                        have qq89 := Oom.fuse_neg _ _ _ _ _ _ qq88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq85
                                        have qq90 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
                                        have qq91 := Oom.fuse_cancel _ _ _ _ _ _ qq90 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq92 := Oom.fuse_both _ _ _ _ _ _ qq91 Oom.dotU (Int.negSucc 0) (Int.negSucc 59) (Int.negSucc 0) rfl
                                        have qq93 := Oom.fuse_pos _ _ _ _ _ _ qq92 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq82
                                        have qq94 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 118) Oom.dotU (Oom.dot (Int.ofNat 1) qq43 Oom.dotZ))) _ qq93
                                        have qq95 := Oom.FM.Forward.lift3 _ _ _ _ qq50 qq89 (@Oom.FM.Forward.constImp _ _ qq72) qq94
                                        have qq96 := Oom.fuse_cancel _ _ _ _ _ _ qq12 qq43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq97 := Oom.fuse_both _ _ _ _ _ _ qq96 Oom.dotU (Int.ofNat 119) (Int.negSucc 118) (Int.ofNat 0) rfl
                                        have qq98 := Oom.fuse_pos _ _ _ _ _ _ qq97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq95)
                                        have qq99 := Oom.fuse_left _ _ _ _ _ _ qq8 qq43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq100 := Oom.fuse_cancel _ _ _ _ _ _ qq99 (Oom.L R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have qq101 := Oom.fuse_both _ _ _ _ _ _ qq100 Oom.dotU (Int.ofNat 0) (Int.negSucc 118) (Int.ofNat 119) (@Eq.refl ℤ (Int.ofNat 119))
                                        have qq102 := Oom.fuse_neg _ _ _ _ _ _ qq101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq98
                                        have qq103 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq45 qq102)
                                        have qq104 := Oom.fuse_cancel _ _ _ _ _ _ qq54 (Oom.L R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq105 := Oom.fuse_both _ _ _ _ _ _ qq104 Oom.dotU (Int.ofNat 178) (Int.negSucc 118) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                        have qq106 := Oom.fuse_pos _ _ _ _ _ _ qq105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq32 qq103
                                        have qq107 := Oom.fuse_left _ _ _ _ _ _ qq24 (Oom.L R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq108 := Oom.fuse_cancel _ _ _ _ _ _ qq107 qq34 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have qq109 := Oom.fuse_both _ _ _ _ _ _ qq108 Oom.dotU (Int.ofNat 0) (Int.negSucc 177) (Int.ofNat 178) (@Eq.refl ℤ (Int.ofNat 178))
                                        have qq110 := Oom.fuse_neg _ _ _ _ _ _ qq109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq106
                                        have qq111 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 120)
                                        have qq112 := Oom.fuse_cancel _ _ _ _ _ _ qq111 (Oom.L R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq113 := Oom.fuse_both _ _ _ _ _ _ qq112 Oom.dotU (Int.negSucc 0) (Int.negSucc 118) (Int.negSucc 0) rfl
                                        have qq114 := Oom.fuse_pos _ _ _ _ _ _ qq113 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq103
                                        have qq115 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 177) Oom.dotU (Oom.dot (Int.ofNat 1) qq34 Oom.dotZ))) _ qq114
                                        have qq116 := Oom.FM.Forward.lift3 _ _ _ _ qq41 qq110 (@Oom.FM.Forward.constImp _ _ qq72) qq115
                                        have qq117 := Oom.fuse_cancel _ _ _ _ _ _ qq12 qq34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq118 := Oom.fuse_both _ _ _ _ _ _ qq117 Oom.dotU (Int.ofNat 178) (Int.negSucc 177) (Int.ofNat 0) rfl
                                        have qq119 := Oom.fuse_pos _ _ _ _ _ _ qq118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq116)
                                        have qq120 := Oom.fuse_left _ _ _ _ _ _ qq8 qq34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq121 := Oom.fuse_cancel _ _ _ _ _ _ qq120 (Oom.L R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have qq122 := Oom.fuse_both _ _ _ _ _ _ qq121 Oom.dotU (Int.ofNat 0) (Int.negSucc 177) (Int.ofNat 178) (@Eq.refl ℤ (Int.ofNat 178))
                                        have qq123 := Oom.fuse_neg _ _ _ _ _ _ qq122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq119
                                        have qq124 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq36 qq123)
                                        have qq125 := Oom.fuse_cancel _ _ _ _ _ _ qq54 (Oom.L R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq126 := Oom.fuse_both _ _ _ _ _ _ qq125 Oom.dotU (Int.ofNat 237) (Int.negSucc 177) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                        have qq127 := Oom.fuse_pos _ _ _ _ _ _ qq126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq32 qq124
                                        have qq128 := Oom.fuse_neg _ _ _ _ _ _ qq27 rfl rfl rfl false false qq127
                                        have qq129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 179)
                                        have qq130 := Oom.fuse_cancel _ _ _ _ _ _ qq129 (Oom.L R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq131 := Oom.fuse_both _ _ _ _ _ _ qq130 Oom.dotU (Int.negSucc 0) (Int.negSucc 177) (Int.negSucc 0) rfl
                                        have qq132 := Oom.fuse_pos _ _ _ _ _ _ qq131 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq124
                                        have qq133 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 236) Oom.dotU (Oom.dot (Int.ofNat 1) qq16 Oom.dotZ))) _ qq132
                                        have qq134 := Oom.FM.Forward.lift3 _ _ _ _ qq23 qq128 (@Oom.FM.Forward.constImp _ _ qq72) qq133
                                        have qq135 := Oom.fuse_cancel _ _ _ _ _ _ qq12 qq16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have qq136 := Oom.fuse_both _ _ _ _ _ _ qq135 Oom.dotU (Int.ofNat 237) (Int.negSucc 236) (Int.ofNat 0) rfl
                                        have qq137 := Oom.fuse_pos _ _ _ _ _ _ qq136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq134)
                                        have qq138 := Oom.fuse_left _ _ _ _ _ _ qq8 qq16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have qq139 := Oom.fuse_cancel _ _ _ _ _ _ qq138 (Oom.L dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have qq140 := Oom.fuse_both _ _ _ _ _ _ qq139 Oom.dotU (Int.ofNat 0) (Int.negSucc 236) (Int.ofNat 237) (@Eq.refl ℤ (Int.ofNat 237))
                                        have qq141 := Oom.fuse_neg _ _ _ _ _ _ qq140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq137
                                        have qq142 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq18 qq141)
                                        have qq143 := Oom.fuse_pos _ _ _ _ _ _ qq14 rfl rfl rfl true _ Oom.miss_zero qq142
                                        have qq144 := Oom.fuse_neg _ _ _ _ _ _ qq11 rfl rfl rfl true true qq143
                                        have qq147 := fun (qq1 : Nat.lt dS 4) => have qq7 := (fun (qq5 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) (Oom.dot (Int.negSucc 0) (Oom.L dS) Oom.dotZ)))) =>
                                          And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq5) :); have qq145 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq7 qq144) :);
                                          have qq146 := (Oom.fuse_pos _ _ _ _ _ _ qq4 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq145 :); (Oom.Laws.L_num_up 4 4 rfl 2 rfl qq146 :)
                                        exact Nat.le_of_not_gt qq147))
  have S_lower : S ≥ gap * dS := by (set_option backward.isDefEq.respectTransparency false in
                                     let qq3 := Oom.L (shield 1000000000000000000 * dS)
                                     have qq5 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * dS))
                                     have qq7 := fun (qq2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 (Oom.dot (Int.ofNat 1) (Oom.L dS) (Oom.dot (Int.ofNat 1) (Oom.L
                                       (shield 1000000000000000000)) Oom.dotZ))))) (qq4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 Oom.dotZ))) => And.left qq5 (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.ins _ qq3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq2) qq4
                                     have qq8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                     have qq9 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq10 := Oom.fuse_right _ _ _ _ _ _ qq9 (Oom.L dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq11 := Oom.fuse_cancel _ _ _ _ _ _ qq10 qq3 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq12 := Oom.fuse_both _ _ _ _ _ _ qq11 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have qq13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                     have qq14 := Oom.fuse_both _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
                                     have qq15 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.L dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq16 := Oom.fuse_both _ _ _ _ _ _ qq15 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                     have qq17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 297)
                                     have qq18 := Oom.fuse_cancel _ _ _ _ _ _ qq17 (Oom.L (shield 1000000000000000000)) (Int.negSucc 4) (Int.ofNat 1) rfl
                                     have qq19 := Oom.fuse_both _ _ _ _ _ _ qq18 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
                                     have qq20 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                     have qq21 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq20
                                     have qq22 := Oom.fuse_pos _ _ _ _ _ _ qq19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq21
                                     let qq24 := Oom.L (shield 1000000000000000000 * R)
                                     have qq26 := fun (qq23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L dS) (Oom.dot (Int.negSucc 0) qq24 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ hc (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.step _ _ qq24 _ _ _ rfl) qq23)
                                     have qq27 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 3) (Int.ofNat 4) rfl
                                     have qq28 := Oom.fuse_left _ _ _ _ _ _ qq27 qq24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq29 := Oom.fuse_cancel _ _ _ _ _ _ qq28 (Oom.L dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq30 := Oom.fuse_both _ _ _ _ _ _ qq29 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have qq35 := fun (qq31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq24 (Oom.dot (Int.negSucc 0) (Oom.L R) (Oom.dot (Int.negSucc 0) (Oom.L
                                       (shield 1000000000000000000)) Oom.dotZ))))) (qq32 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (qq33 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L R) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq24 _ _ _
                                       (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq31) qq32 qq33
                                     have qq36 := Oom.fuse_both _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 3) (Int.ofNat 3) rfl
                                     have qq37 := Oom.fuse_left _ _ _ _ _ _ qq36 (Oom.L R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq38 := Oom.fuse_cancel _ _ _ _ _ _ qq37 qq24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq39 := Oom.fuse_both _ _ _ _ _ _ qq38 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     let qq41 := Oom.L (shield 1000000000000000000 * R0)
                                     have qq43 := fun (qq40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L R) (Oom.dot (Int.negSucc 0) qq41 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ hb (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.step _ _ qq41 _ _ _ rfl) qq40)
                                     have qq44 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 2) (Int.ofNat 3) rfl
                                     have qq45 := Oom.fuse_left _ _ _ _ _ _ qq44 qq41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq46 := Oom.fuse_cancel _ _ _ _ _ _ qq45 (Oom.L R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq47 := Oom.fuse_both _ _ _ _ _ _ qq46 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have qq52 := fun (qq48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq41 (Oom.dot (Int.negSucc 0) (Oom.L R0) (Oom.dot (Int.negSucc 0) (Oom.L
                                       (shield 1000000000000000000)) Oom.dotZ))))) (qq49 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (qq50 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L R0) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq41 _ _ _
                                       (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq48) qq49 qq50
                                     have qq53 := Oom.fuse_both _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 2) (Int.ofNat 2) rfl
                                     have qq54 := Oom.fuse_left _ _ _ _ _ _ qq53 (Oom.L R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq55 := Oom.fuse_cancel _ _ _ _ _ _ qq54 qq41 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq56 := Oom.fuse_both _ _ _ _ _ _ qq55 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     let qq58 := Oom.L (shield 1000000000000000000 * M)
                                     have qq60 := fun (qq57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L R0) (Oom.dot (Int.negSucc 0) qq58 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ha (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.step _ _ qq58 _ _ _ rfl) qq57)
                                     have qq61 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 1) (Int.ofNat 2) rfl
                                     have qq62 := Oom.fuse_left _ _ _ _ _ _ qq61 qq58 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq63 := Oom.fuse_cancel _ _ _ _ _ _ qq62 (Oom.L R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq64 := Oom.fuse_both _ _ _ _ _ _ qq63 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have qq69 := fun (qq65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq58 (Oom.dot (Int.negSucc 0) (Oom.L M) (Oom.dot (Int.negSucc 0) (Oom.L
                                       (shield 1000000000000000000)) Oom.dotZ))))) (qq66 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (qq67 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L M) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq58 _ _ _
                                       (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq65) qq66 qq67
                                     have qq70 := Oom.fuse_both _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 1) rfl
                                     have qq71 := Oom.fuse_left _ _ _ _ _ _ qq70 (Oom.L M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq72 := Oom.fuse_cancel _ _ _ _ _ _ qq71 qq58 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq73 := Oom.fuse_both _ _ _ _ _ _ qq72 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have qq76 := fun (qq74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L M) (Oom.dot (Int.negSucc 0) (Oom.L (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                       Oom.Laws.L_leRow _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq74)
                                     have qq77 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq78 := Oom.fuse_left _ _ _ _ _ _ qq77 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq79 := Oom.fuse_cancel _ _ _ _ _ _ qq78 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq80 := Oom.fuse_both _ _ _ _ _ _ qq79 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have qq81 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq82 := Oom.fuse_left _ _ _ _ _ _ qq81 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq83 := Oom.fuse_cancel _ _ _ _ _ _ qq82 (Oom.L (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq84 := Oom.fuse_both _ _ _ _ _ _ qq83 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have qq85 := Oom.fuse_neg _ _ _ _ _ _ qq84 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                       (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true))))
                                     have qq86 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                     have qq87 := Oom.fuse_cancel _ _ _ _ _ _ qq86 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq88 := Oom.fuse_both _ _ _ _ _ _ qq87 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq89 := Oom.fuse_pos _ _ _ _ _ _ qq88 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
                                     have qq90 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                                       (shield 1000000000000000000)) Oom.dotZ)))) _ qq89
                                     have qq91 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                     have qq92 := Oom.fuse_cancel _ _ _ _ _ _ qq91 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq93 := Oom.fuse_both _ _ _ _ _ _ qq92 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                     have qq94 := Oom.fuse_pos _ _ _ _ _ _ qq93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq21
                                     have qq95 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                                       (shield 1000000000000000000)) Oom.dotZ)))) _ qq94
                                     have qq96 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot
                                       (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) _ (@Oom.Laws.L_mulRow_lo _ _ _ rfl) qq85 qq90 qq95
                                     have qq97 := Oom.fuse_cancel _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq98 := Oom.fuse_cancel _ _ _ _ _ _ qq97 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq99 := Oom.fuse_both _ _ _ _ _ _ qq98 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq100 := Oom.fuse_pos _ _ _ _ _ _ qq99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq96)
                                     have qq101 := Oom.fuse_neg _ _ _ _ _ _ qq80 rfl rfl rfl false false qq100
                                     have qq102 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq76 qq101)
                                     have qq103 := Oom.fuse_cancel _ _ _ _ _ _ qq97 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq104 := Oom.fuse_both _ _ _ _ _ _ qq103 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq105 := Oom.fuse_pos _ _ _ _ _ _ qq104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq102
                                     have qq106 := Oom.fuse_neg _ _ _ _ _ _ qq73 rfl rfl rfl false false qq105
                                     have qq107 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
                                     have qq108 := Oom.fuse_cancel _ _ _ _ _ _ qq107 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq109 := Oom.fuse_both _ _ _ _ _ _ qq108 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
                                     have qq110 := Oom.fuse_pos _ _ _ _ _ _ qq109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq21
                                     have qq111 := Oom.fuse_right _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq112 := Oom.fuse_cancel _ _ _ _ _ _ qq111 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq113 := Oom.fuse_both _ _ _ _ _ _ qq112 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                     have qq114 := Oom.fuse_pos _ _ _ _ _ _ qq113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq110 qq102
                                     have qq115 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq58 (Oom.dot (Int.negSucc 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) _ qq114
                                     have qq116 := Oom.FM.Forward.lift3 _ _ _ _ qq69 qq106 (@Oom.FM.Forward.constImp _ _ qq94) qq115
                                     have qq117 := Oom.fuse_cancel _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.ofNat 2) (Int.negSucc 1) rfl
                                     have qq118 := Oom.fuse_cancel _ _ _ _ _ _ qq117 qq58 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq119 := Oom.fuse_both _ _ _ _ _ _ qq118 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq120 := Oom.fuse_pos _ _ _ _ _ _ qq119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq116)
                                     have qq121 := Oom.fuse_neg _ _ _ _ _ _ qq64 rfl rfl rfl false false qq120
                                     have qq122 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq60 qq121)
                                     have qq123 := Oom.fuse_cancel _ _ _ _ _ _ qq117 (Oom.L R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq124 := Oom.fuse_both _ _ _ _ _ _ qq123 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq125 := Oom.fuse_pos _ _ _ _ _ _ qq124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq122
                                     have qq126 := Oom.fuse_neg _ _ _ _ _ _ qq56 rfl rfl rfl false false qq125
                                     have qq127 := Oom.fuse_right _ _ _ _ _ _ qq86 (Oom.L (shield 1000000000000000000)) (Int.negSucc 1) (Int.negSucc 0) rfl
                                     have qq128 := Oom.fuse_cancel _ _ _ _ _ _ qq127 (Oom.L R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq129 := Oom.fuse_both _ _ _ _ _ _ qq128 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                     have qq130 := Oom.fuse_pos _ _ _ _ _ _ qq129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq94 qq122
                                     have qq131 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq41 (Oom.dot (Int.negSucc 2) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) _ qq130
                                     have qq132 := Oom.FM.Forward.lift3 _ _ _ _ qq52 qq126 (@Oom.FM.Forward.constImp _ _ qq94) qq131
                                     have qq133 := Oom.fuse_cancel _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.ofNat 3) (Int.negSucc 2) rfl
                                     have qq134 := Oom.fuse_cancel _ _ _ _ _ _ qq133 qq41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq135 := Oom.fuse_both _ _ _ _ _ _ qq134 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq136 := Oom.fuse_pos _ _ _ _ _ _ qq135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq132)
                                     have qq137 := Oom.fuse_neg _ _ _ _ _ _ qq47 rfl rfl rfl false false qq136
                                     have qq138 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq43 qq137)
                                     have qq139 := Oom.fuse_cancel _ _ _ _ _ _ qq133 (Oom.L R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq140 := Oom.fuse_both _ _ _ _ _ _ qq139 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq141 := Oom.fuse_pos _ _ _ _ _ _ qq140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq138
                                     have qq142 := Oom.fuse_neg _ _ _ _ _ _ qq39 rfl rfl rfl false false qq141
                                     have qq143 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 179)
                                     have qq144 := Oom.fuse_cancel _ _ _ _ _ _ qq143 (Oom.L (shield 1000000000000000000)) (Int.negSucc 2) (Int.ofNat 1) rfl
                                     have qq145 := Oom.fuse_both _ _ _ _ _ _ qq144 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
                                     have qq146 := Oom.fuse_pos _ _ _ _ _ _ qq145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq21
                                     have qq147 := Oom.fuse_right _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.negSucc 2) (Int.negSucc 2) rfl
                                     have qq148 := Oom.fuse_cancel _ _ _ _ _ _ qq147 (Oom.L R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq149 := Oom.fuse_both _ _ _ _ _ _ qq148 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                     have qq150 := Oom.fuse_pos _ _ _ _ _ _ qq149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq146 qq138
                                     have qq151 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq24 (Oom.dot (Int.negSucc 3) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) _ qq150
                                     have qq152 := Oom.FM.Forward.lift3 _ _ _ _ qq35 qq142 (@Oom.FM.Forward.constImp _ _ qq94) qq151
                                     have qq153 := Oom.fuse_cancel _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.ofNat 4) (Int.negSucc 3) rfl
                                     have qq154 := Oom.fuse_cancel _ _ _ _ _ _ qq153 qq24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq155 := Oom.fuse_both _ _ _ _ _ _ qq154 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq156 := Oom.fuse_pos _ _ _ _ _ _ qq155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq152)
                                     have qq157 := Oom.fuse_neg _ _ _ _ _ _ qq30 rfl rfl rfl false false qq156
                                     have qq158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq26 qq157)
                                     have qq159 := Oom.fuse_pos _ _ _ _ _ _ qq16 rfl rfl rfl true _ qq22 qq158
                                     have qq160 := Oom.fuse_neg _ _ _ _ _ _ qq12 rfl rfl rfl false false qq159
                                     have qq161 := Oom.fuse_left _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq162 := Oom.fuse_both _ _ _ _ _ _ qq161 (Oom.L dS) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) rfl
                                     have qq163 := Oom.fuse_cancel _ _ _ _ _ _ qq162 qq3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq164 := Oom.fuse_both _ _ _ _ _ _ qq163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 178)
                                     have qq166 := Oom.fuse_cancel _ _ _ _ _ _ qq165 (Oom.L (shield 1000000000000000000)) (Int.negSucc 2) (Int.ofNat 1) rfl
                                     have qq167 := Oom.fuse_both _ _ _ _ _ _ qq166 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                     have qq168 := Oom.fuse_pos _ _ _ _ _ _ qq167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq21
                                     have qq169 := Oom.fuse_both _ _ _ _ _ _ qq13 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 3) (Int.negSucc 2) rfl
                                     have qq170 := Oom.fuse_cancel _ _ _ _ _ _ qq169 (Oom.L dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq171 := Oom.fuse_both _ _ _ _ _ _ qq170 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have qq172 := Oom.fuse_pos _ _ _ _ _ _ qq171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq168 qq158
                                     have qq176 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L dS) (Int.negSucc 1) (Int.ofNat 2) rfl
                                     have qq177 := Oom.fuse_left _ _ _ _ _ _ qq176 (Oom.L S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq178 := Oom.fuse_cancel _ _ _ _ _ _ qq177 qq3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq179 := Oom.fuse_both _ _ _ _ _ _ qq178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq182 := fun (qq180 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L S) (Oom.dot (Int.negSucc 0) (Oom.L (dS ^ 2)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ Sq
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq180)
                                     have qq183 := Oom.fuse_cancel _ _ _ _ _ _ qq13 (Oom.L dS) (Int.ofNat 2) (Int.negSucc 1) rfl
                                     have qq184 := Oom.fuse_cancel _ _ _ _ _ _ qq183 (Oom.L (dS ^ 2) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq185 := Oom.fuse_both _ _ _ _ _ _ qq184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq186 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (dS ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                     have qq187 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (dS ^ 2)) (Oom.dot (Int.negSucc 1) (Oom.L dS) Oom.dotZ)) :) qq186
                                     have qq188 := Oom.fuse_pos _ _ _ _ _ _ qq185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq187
                                     have qq189 := Oom.fuse_left _ _ _ _ _ _ qq176 (Oom.L (dS ^ 2) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq190 := Oom.fuse_cancel _ _ _ _ _ _ qq189 (Oom.L S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq191 := Oom.fuse_both _ _ _ _ _ _ qq190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq192 := Oom.fuse_neg _ _ _ _ _ _ qq191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq188
                                     have qq193 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq182 qq192)
                                     have qq194 := Oom.fuse_cancel _ _ _ _ _ _ qq183 (Oom.L S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq195 := Oom.fuse_both _ _ _ _ _ _ qq194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq196 := Oom.fuse_pos _ _ _ _ _ _ qq195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq193
                                     have qq197 := Oom.fuse_neg _ _ _ _ _ _ qq179 rfl rfl rfl true true qq196
                                     have qq201 := fun (qq1 : Nat.lt S (shield 1000000000000000000 * dS)) => have qq175 := (fun (qq173 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq3 (Oom.dot (Int.negSucc 0)
                                       (Oom.L S) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ qq3 _ _ rfl) qq173) :); have qq198 := (Oom.FM.Forward.toHolds _ _
                                       (Oom.FM.Forward.lift1 _ _ qq175 qq197) :); have qq199 := (Oom.fuse_pos _ _ _ _ _ _ qq164 rfl rfl rfl false _ qq172 qq198 :);
                                       (Oom.FM.Forward.lift2 _ _ _ qq7 (@Oom.FM.Forward.trivialImp _) qq160 qq199 :)
                                     exact Nat.le_of_not_gt qq201)
  have dp_lower : dp ≥ gap * S := by (set_option backward.isDefEq.respectTransparency false in
                                      let qq3 := Oom.L (shield 1000000000000000000 * S)
                                      have qq5 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * S))
                                      have qq7 := fun (qq2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 (Oom.dot (Int.ofNat 1) (Oom.L S) (Oom.dot (Int.ofNat 1) (Oom.L
                                        (shield 1000000000000000000)) Oom.dotZ))))) (qq4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 Oom.dotZ))) => And.left qq5 (@Oom.Order.restore _ _ _ _
                                        (@Oom.Order.ins _ qq3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq2) qq4
                                      have qq8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                      have qq9 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq10 := Oom.fuse_right _ _ _ _ _ _ qq9 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq11 := Oom.fuse_left _ _ _ _ _ _ qq10 (Oom.L S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                      have qq12 := Oom.fuse_cancel _ _ _ _ _ _ qq11 qq3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq13 := Oom.fuse_both _ _ _ _ _ _ qq12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                      have qq14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                      have qq15 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq16 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.L S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq17 := Oom.fuse_both _ _ _ _ _ _ qq16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                      have qq18 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dS :)))
                                      have qq19 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq20 := Oom.fuse_left _ _ _ _ _ _ qq19 (Oom.L (2 ^ dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq21 := Oom.fuse_cancel _ _ _ _ _ _ qq20 (Oom.L S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq22 := Oom.fuse_both _ _ _ _ _ _ qq21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq23 := Oom.fuse_neg _ _ _ _ _ _ qq22 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq15 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                        (@Eq.refl ℤ (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_up dS _ (@Eq.refl ℕ (2 ^ dS :)))))
                                      have qq24 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dS)) Oom.dotZ))) :) _ qq18 qq23
                                      have qq25 := Oom.fuse_pos _ _ _ _ _ _ qq17 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq24)
                                      have qq26 := Oom.fuse_neg _ _ _ _ _ _ qq13 rfl rfl rfl false false qq25
                                      have qq27 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq28 := Oom.fuse_right _ _ _ _ _ _ qq27 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq29 := Oom.fuse_cancel _ _ _ _ _ _ qq28 qq3 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq30 := Oom.fuse_both _ _ _ _ _ _ qq29 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                      have qq31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000060)
                                      have qq32 := Oom.fuse_cancel _ _ _ _ _ _ qq31 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq33 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000059)
                                      have qq34 := Oom.fuse_both _ _ _ _ _ _ qq32 Oom.dotU (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 58) (Int.negSucc 0) qq33
                                      have qq35 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                      have qq36 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq35
                                      have qq37 := Oom.fuse_pos _ _ _ _ _ _ qq34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq36
                                      have qq40 := fun (qq38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * R)) Oom.dotZ)))) =>
                                        Oom.Laws.V_le _ _ hc (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq38)
                                      have qq41 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R)) _ (shield_eq 1000000000000000000)
                                      have qq42 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                      have qq43 := Oom.fuse_left _ _ _ _ _ _ qq42 (Oom.V R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                      have qq44 := Oom.fuse_cancel _ _ _ _ _ _ qq43 (Oom.V (shield 1000000000000000000 * R)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq45 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                      have qq46 := Oom.fuse_both _ _ _ _ _ _ qq44 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                        (Int.ofNat 2000000000000000000000000000000000000000000000000000000) qq45
                                      have qq49 := fun (qq47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * R0)) Oom.dotZ)))) =>
                                        Oom.Laws.V_le _ _ hb (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq47)
                                      have qq50 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R0)) _ (shield_eq 1000000000000000000)
                                      have qq51 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq52 := Oom.fuse_both _ _ _ _ _ _ qq51 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                      have qq55 := fun (qq53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * M)) Oom.dotZ)))) =>
                                        Oom.Laws.V_le _ _ ha (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq53)
                                      have qq56 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * M)) _ (shield_eq 1000000000000000000)
                                      have qq57 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq58 := Oom.fuse_both _ _ _ _ _ _ qq57 Oom.dotU (Int.ofNat 2000000000000000000) (Int.negSucc 1999999999999999999) (Int.ofNat 0) rfl
                                      have qq61 := fun (qq59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V M) (Oom.dot (Int.negSucc 0) (Oom.V (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                        Oom.Laws.V_le _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq59)
                                      have qq62 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq63 := Oom.fuse_both _ _ _ _ _ _ qq62 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
                                      have qq64 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 2) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 2)))
                                      have qq65 := Oom.fuse_pos _ _ _ _ _ _ qq63 rfl rfl rfl true _ Oom.miss_zero qq64
                                      have qq66 := Oom.fuse_left _ _ _ _ _ _ qq42 (Oom.V 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                      have qq67 := Oom.fuse_cancel _ _ _ _ _ _ qq66 (Oom.V (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq68 := Oom.fuse_both _ _ _ _ _ _ qq67 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                      have qq69 := Oom.fuse_neg _ _ _ _ _ _ qq68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq65
                                      have qq70 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 999999999999999999)
                                        (Oom.V 2) Oom.dotZ)))) _ (@Oom.Laws.V_mul_r_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) qq69
                                      have qq71 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq72 := Oom.fuse_both _ _ _ _ _ _ qq71 Oom.dotU (Int.ofNat 2000000000000000000) (Int.negSucc 1999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq73 := Oom.fuse_pos _ _ _ _ _ _ qq72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq70)
                                      have qq74 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq75 := Oom.fuse_cancel _ _ _ _ _ _ qq74 (Oom.V M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq76 := Oom.fuse_both _ _ _ _ _ _ qq75 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2000000000000000000) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                      have qq77 := Oom.fuse_neg _ _ _ _ _ _ qq76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq73
                                      have qq78 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq61 qq77)
                                      have qq79 := Oom.fuse_pos _ _ _ _ _ _ qq58 rfl rfl rfl true _ Oom.miss_zero qq78
                                      have qq80 := Oom.fuse_left _ _ _ _ _ _ qq42 (Oom.V M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                      have qq81 := Oom.fuse_cancel _ _ _ _ _ _ qq80 (Oom.V (shield 1000000000000000000 * M)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq82 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000)
                                      have qq83 := Oom.fuse_both _ _ _ _ _ _ qq81 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 2000000000000000000) qq82
                                      have qq84 := Oom.fuse_neg _ _ _ _ _ _ qq83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq79
                                      have qq85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * M)) (Oom.dot (Int.negSucc 999999999999999999)
                                        (Oom.V M) Oom.dotZ)))) _ qq56 qq84
                                      have qq86 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq87 := Oom.fuse_both _ _ _ _ _ _ qq86 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq88 := Oom.fuse_pos _ _ _ _ _ _ qq87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq85)
                                      have qq89 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq90 := Oom.fuse_cancel _ _ _ _ _ _ qq89 (Oom.V R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq91 := Oom.fuse_both _ _ _ _ _ _ qq90 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 2000000000000000000000000000000000000) qq82
                                      have qq92 := Oom.fuse_neg _ _ _ _ _ _ qq91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq88
                                      have qq93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq55 qq92)
                                      have qq94 := Oom.fuse_pos _ _ _ _ _ _ qq52 rfl rfl rfl true _ Oom.miss_zero qq93
                                      have qq95 := Oom.fuse_left _ _ _ _ _ _ qq42 (Oom.V R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                      have qq96 := Oom.fuse_cancel _ _ _ _ _ _ qq95 (Oom.V (shield 1000000000000000000 * R0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq97 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000)
                                      have qq98 := Oom.fuse_both _ _ _ _ _ _ qq96 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 2000000000000000000000000000000000000) qq97
                                      have qq99 := Oom.fuse_neg _ _ _ _ _ _ qq98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq94
                                      have qq100 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * R0)) (Oom.dot (Int.negSucc 999999999999999999)
                                        (Oom.V R0) Oom.dotZ)))) _ qq50 qq99
                                      have qq101 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq102 := Oom.fuse_both _ _ _ _ _ _ qq101 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                        (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq103 := Oom.fuse_pos _ _ _ _ _ _ qq102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq100)
                                      have qq104 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq105 := Oom.fuse_cancel _ _ _ _ _ _ qq104 (Oom.V R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq106 := Oom.fuse_both _ _ _ _ _ _ qq105 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                        (Int.ofNat 2000000000000000000000000000000000000000000000000000000) qq97
                                      have qq107 := Oom.fuse_neg _ _ _ _ _ _ qq106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq103
                                      have qq108 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq49 qq107)
                                      have qq109 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq110 := Oom.fuse_both _ _ _ _ _ _ qq109 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                        (Int.ofNat 0) rfl
                                      have qq111 := Oom.fuse_pos _ _ _ _ _ _ qq110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq108
                                      have qq112 := Oom.fuse_neg _ _ _ _ _ _ qq46 rfl rfl rfl false false qq111
                                      have qq113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * R)) (Oom.dot (Int.negSucc 999999999999999999)
                                        (Oom.V R) Oom.dotZ)))) _ qq41 qq112
                                      have qq114 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq115 := Oom.fuse_both _ _ _ _ _ _ qq114 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                        (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq116 := Oom.fuse_pos _ _ _ _ _ _ qq115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq113)
                                      have qq117 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq118 := Oom.fuse_cancel _ _ _ _ _ _ qq117 (Oom.V dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq119 := Oom.fuse_both _ _ _ _ _ _ qq118 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                        (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000) qq45
                                      have qq120 := Oom.fuse_neg _ _ _ _ _ _ qq119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq116
                                      have qq121 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq40 qq120)
                                      have qq122 := Oom.fuse_left _ _ _ _ _ _ qq14 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq123 := Oom.fuse_cancel _ _ _ _ _ _ qq122 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq124 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                      have qq125 := Oom.fuse_both _ _ _ _ _ _ qq123 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                        (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000) qq124
                                      have qq126 := Oom.fuse_pos _ _ _ _ _ _ qq125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq37 qq121
                                      have qq127 := Oom.fuse_neg _ _ _ _ _ _ qq30 rfl rfl rfl false false qq126
                                      have qq128 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq129 := Oom.fuse_cancel _ _ _ _ _ _ qq128 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq130 := Oom.fuse_cancel _ _ _ _ _ _ qq129 qq3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq131 := Oom.fuse_both _ _ _ _ _ _ qq130 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                      have qq135 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq136 := Oom.fuse_right _ _ _ _ _ _ qq135 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq137 := Oom.fuse_left _ _ _ _ _ _ qq136 (Oom.L dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                      have qq138 := Oom.fuse_cancel _ _ _ _ _ _ qq137 qq3 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq139 := Oom.fuse_both _ _ _ _ _ _ qq138 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq142 := fun (qq140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L dp) (Oom.dot (Int.negSucc 0) (Oom.L (M * S)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                        (@Eq.refl ℕ (M * S))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq140)
                                      have qq147 := fun (qq143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (M * S)) (Oom.dot (Int.negSucc 0) (Oom.L S) (Oom.dot (Int.negSucc 0) (Oom.L M) Oom.dotZ)))))
                                        (qq144 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L M) Oom.dotZ))) (qq145 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                        (Oom.L S) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq143) qq144 qq145
                                      have qq148 := Oom.fuse_left _ _ _ _ _ _ qq136 (Oom.L M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq149 := Oom.fuse_left _ _ _ _ _ _ qq148 (Oom.L S) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                      have qq150 := Oom.fuse_cancel _ _ _ _ _ _ qq149 (Oom.L (M * S)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq151 := Oom.fuse_both _ _ _ _ _ _ qq150 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                      have qq152 := Oom.fuse_left _ _ _ _ _ _ qq14 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq153 := Oom.fuse_cancel _ _ _ _ _ _ qq152 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq154 := Oom.fuse_left _ _ _ _ _ _ qq153 (Oom.L M) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                      have qq155 := Oom.fuse_cancel _ _ _ _ _ _ qq154 (Oom.L S) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq156 := Oom.fuse_both _ _ _ _ _ _ qq155 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                      have qq159 := fun (qq157 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L M) (Oom.dot (Int.negSucc 0) (Oom.L (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                        Oom.Laws.L_leRow _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq157)
                                      have qq160 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq161 := Oom.fuse_left _ _ _ _ _ _ qq160 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq162 := Oom.fuse_cancel _ _ _ _ _ _ qq161 (Oom.L (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq163 := Oom.fuse_both _ _ _ _ _ _ qq162 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                      have qq164 := Oom.fuse_neg _ _ _ _ _ _ qq163 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq14 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                        (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1
                                        (@Eq.refl Bool true))))
                                      have qq165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                      have qq166 := Oom.fuse_cancel _ _ _ _ _ _ qq165 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq167 := Oom.fuse_both _ _ _ _ _ _ qq166 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq168 := Oom.fuse_pos _ _ _ _ _ _ qq167 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                                      have qq169 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                                        (shield 1000000000000000000)) Oom.dotZ)))) _ qq168
                                      have qq170 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                      have qq171 := Oom.fuse_cancel _ _ _ _ _ _ qq170 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq172 := Oom.fuse_both _ _ _ _ _ _ qq171 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                      have qq173 := Oom.fuse_pos _ _ _ _ _ _ qq172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq36
                                      have qq174 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                                        (shield 1000000000000000000)) Oom.dotZ)))) _ qq173
                                      have qq175 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot
                                        (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (Oom.Miss false (Oom.dot
                                        (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) _ (@Oom.Laws.L_mulRow_lo _ _ _ rfl) qq164 qq169 qq174
                                      have qq176 := Oom.fuse_cancel _ _ _ _ _ _ qq128 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq177 := Oom.fuse_both _ _ _ _ _ _ qq176 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq178 := Oom.fuse_pos _ _ _ _ _ _ qq177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq175)
                                      have qq179 := Oom.fuse_left _ _ _ _ _ _ qq135 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq180 := Oom.fuse_cancel _ _ _ _ _ _ qq179 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq181 := Oom.fuse_both _ _ _ _ _ _ qq180 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                      have qq182 := Oom.fuse_neg _ _ _ _ _ _ qq181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq178
                                      have qq183 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq159 qq182)
                                      have qq184 := Oom.fuse_cancel _ _ _ _ _ _ qq128 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq185 := Oom.fuse_both _ _ _ _ _ _ qq184 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq186 := Oom.fuse_pos _ _ _ _ _ _ qq185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq183
                                      have qq189 := fun (qq187 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L S) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                        (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dS :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq187)
                                      have qq190 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq191 := Oom.fuse_left _ _ _ _ _ _ qq190 (Oom.L (2 ^ dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq192 := Oom.fuse_cancel _ _ _ _ _ _ qq191 (Oom.L S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have qq193 := Oom.fuse_both _ _ _ _ _ _ qq192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq194 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have qq195 := Oom.fuse_cancel _ _ _ _ _ _ qq194 (Oom.L (2 ^ dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq196 := Oom.fuse_both _ _ _ _ _ _ qq195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                      have qq197 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dS)) (Oom.dot (Int.negSucc 0) (Oom.V dS) Oom.dotZ)) :) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                        (2 ^ dS :)))
                                      have qq198 := Oom.fuse_pos _ _ _ _ _ _ qq196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq197
                                      have qq199 := Oom.fuse_neg _ _ _ _ _ _ qq193 rfl rfl rfl false false qq198
                                      have qq200 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq189 qq199)
                                      have qq201 := Oom.fuse_pos _ _ _ _ _ _ qq156 rfl rfl rfl true _ qq186 qq200
                                      have qq202 := Oom.fuse_neg _ _ _ _ _ _ qq151 rfl rfl rfl false false qq201
                                      have qq203 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
                                      have qq204 := Oom.fuse_cancel _ _ _ _ _ _ qq203 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq205 := Oom.fuse_both _ _ _ _ _ _ qq204 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
                                      have qq206 := Oom.fuse_pos _ _ _ _ _ _ qq205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq36
                                      have qq207 := Oom.fuse_right _ _ _ _ _ _ qq14 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq208 := Oom.fuse_cancel _ _ _ _ _ _ qq207 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq209 := Oom.fuse_both _ _ _ _ _ _ qq208 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                      have qq210 := Oom.fuse_pos _ _ _ _ _ _ qq209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq206 qq183
                                      let qq211 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (M * S)) (Oom.dot (Int.negSucc 0) (Oom.V dS) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))
                                      have qq212 := Oom.FM.Forward.constImp (Oom.Miss false qq211) _ qq210
                                      have qq213 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
                                      have qq214 := Oom.fuse_cancel _ _ _ _ _ _ qq213 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq215 := Oom.fuse_both _ _ _ _ _ _ qq214 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) qq124
                                      have qq216 := Oom.fuse_pos _ _ _ _ _ _ qq215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq121
                                      have qq217 := Oom.fuse_right _ _ _ _ _ _ qq14 (Oom.V dS) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq218 := Oom.fuse_cancel _ _ _ _ _ _ qq217 (Oom.L S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq219 := Oom.fuse_both _ _ _ _ _ _ qq218 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have qq220 := Oom.fuse_pos _ _ _ _ _ _ qq219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq216 qq200
                                      have qq221 := Oom.FM.Forward.constImp (Oom.Miss false qq211) _ qq220
                                      have qq222 := Oom.FM.Forward.lift3 _ _ _ _ qq147 qq202 qq212 qq221
                                      have qq223 := Oom.fuse_cancel _ _ _ _ _ _ qq129 (Oom.L (M * S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq224 := Oom.fuse_both _ _ _ _ _ _ qq223 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq225 := Oom.fuse_pos _ _ _ _ _ _ qq224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq222)
                                      have qq226 := Oom.fuse_left _ _ _ _ _ _ qq136 (Oom.L (M * S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have qq227 := Oom.fuse_cancel _ _ _ _ _ _ qq226 (Oom.L dp) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq228 := Oom.fuse_both _ _ _ _ _ _ qq227 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                      have qq229 := Oom.fuse_neg _ _ _ _ _ _ qq228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq225
                                      have qq230 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq142 qq229)
                                      have qq231 := Oom.fuse_cancel _ _ _ _ _ _ qq129 (Oom.L dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have qq232 := Oom.fuse_both _ _ _ _ _ _ qq231 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have qq233 := Oom.fuse_pos _ _ _ _ _ _ qq232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq230
                                      have qq234 := Oom.fuse_neg _ _ _ _ _ _ qq139 rfl rfl rfl true true qq233
                                      have qq237 := fun (qq1 : Nat.lt dp (shield 1000000000000000000 * S)) => have qq134 := (fun (qq132 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq3 (Oom.dot (Int.negSucc 0)
                                        (Oom.L dp) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ qq3 _ _ rfl) qq132) :); have qq235 := (Oom.FM.Forward.toHolds _ _
                                        (Oom.FM.Forward.lift1 _ _ qq134 qq234) :); have qq236 := (Oom.fuse_pos _ _ _ _ _ _ qq131 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq235 :);
                                        (Oom.FM.Forward.lift2 _ _ _ qq7 qq26 qq127 qq236 :)
                                      exact Nat.le_of_not_gt qq237)
  have dJ_lower : dJ ≥ gap * dp := by (set_option backward.isDefEq.respectTransparency false in
                                       let qq3 := Oom.L (shield 1000000000000000000 * dp)
                                       have qq5 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * dp))
                                       have qq7 := fun (qq2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 (Oom.dot (Int.ofNat 1) (Oom.L dp) (Oom.dot (Int.ofNat 1) (Oom.L
                                         (shield 1000000000000000000)) Oom.dotZ))))) (qq4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 Oom.dotZ))) => And.left qq5 (@Oom.Order.restore _ _ _ _
                                         (@Oom.Order.ins _ qq3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq2) qq4
                                       have qq8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                       have qq9 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq10 := Oom.fuse_right _ _ _ _ _ _ qq9 (Oom.L M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq11 := Oom.fuse_right _ _ _ _ _ _ qq10 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq12 := Oom.fuse_left _ _ _ _ _ _ qq11 (Oom.L dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq13 := Oom.fuse_cancel _ _ _ _ _ _ qq12 qq3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq14 := Oom.fuse_both _ _ _ _ _ _ qq13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                       have qq16 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq17 := Oom.fuse_cancel _ _ _ _ _ _ qq16 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq18 := Oom.fuse_cancel _ _ _ _ _ _ qq17 (Oom.L dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq19 := Oom.fuse_both _ _ _ _ _ _ qq18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq20 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (M * S)))
                                       have qq21 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq22 := Oom.fuse_right _ _ _ _ _ _ qq21 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       let qq23 := Oom.L (M * S)
                                       have qq24 := Oom.fuse_left _ _ _ _ _ _ qq22 qq23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq25 := Oom.fuse_cancel _ _ _ _ _ _ qq24 (Oom.L dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq26 := Oom.fuse_both _ _ _ _ _ _ qq25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq30 := fun (qq27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq23 (Oom.dot (Int.ofNat 1) (Oom.L S) (Oom.dot (Int.ofNat 1) (Oom.L M) Oom.dotZ)))))
                                         (qq28 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq23 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (M * S))) (@Oom.Order.restore _ _ _ _
                                         (@Oom.Order.ins _ qq23 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq27) qq28
                                       have qq31 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq32 := Oom.fuse_right _ _ _ _ _ _ qq31 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq33 := Oom.fuse_left _ _ _ _ _ _ qq32 (Oom.L S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq34 := Oom.fuse_cancel _ _ _ _ _ _ qq33 qq23 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq35 := Oom.fuse_both _ _ _ _ _ _ qq34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq36 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dS :)))
                                       have qq37 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq38 := Oom.fuse_left _ _ _ _ _ _ qq37 (Oom.L (2 ^ dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq39 := Oom.fuse_cancel _ _ _ _ _ _ qq38 (Oom.L S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq40 := Oom.fuse_both _ _ _ _ _ _ qq39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq41 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq42 := Oom.fuse_cancel _ _ _ _ _ _ qq41 (Oom.L (2 ^ dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq43 := Oom.fuse_both _ _ _ _ _ _ qq42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq44 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ dS)) (Oom.dot (Int.ofNat 1) (Oom.V dS) Oom.dotZ)) :) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                         (2 ^ dS :)))
                                       have qq45 := Oom.fuse_pos _ _ _ _ _ _ qq43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq44
                                       have qq46 := Oom.fuse_neg _ _ _ _ _ _ qq40 rfl rfl rfl false false qq45
                                       have qq47 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dS)) Oom.dotZ))) :) _ qq36 qq46
                                       have qq48 := Oom.fuse_cancel _ _ _ _ _ _ qq41 (Oom.L S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq49 := Oom.fuse_both _ _ _ _ _ _ qq48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq50 := Oom.fuse_pos _ _ _ _ _ _ qq49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq47)
                                       have qq51 := Oom.fuse_neg _ _ _ _ _ _ qq35 rfl rfl rfl false false qq50
                                       have qq52 := Oom.fuse_right _ _ _ _ _ _ qq15 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                       have qq53 := Oom.fuse_left _ _ _ _ _ _ qq52 (Oom.L M) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq54 := Oom.fuse_cancel _ _ _ _ _ _ qq53 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq55 := Oom.fuse_both _ _ _ _ _ _ qq54 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq56 := Oom.fuse_right _ _ _ _ _ _ qq15 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq57 := Oom.fuse_left _ _ _ _ _ _ qq56 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                       have qq58 := Oom.fuse_cancel _ _ _ _ _ _ qq57 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq59 := Oom.fuse_both _ _ _ _ _ _ qq58 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                       have qq60 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                       have qq61 := Oom.fuse_left _ _ _ _ _ _ qq60 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq62 := Oom.fuse_cancel _ _ _ _ _ _ qq61 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq63 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000001)
                                       have qq64 := Oom.fuse_both _ _ _ _ _ _ qq62 Oom.dotU (Int.negSucc 1) (Int.negSucc 1999999999999999999) (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000001) qq63
                                       have qq65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000061)
                                       have qq66 := Oom.fuse_cancel _ _ _ _ _ _ qq65 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq67 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000060)
                                       have qq68 := Oom.fuse_both _ _ _ _ _ _ qq66 Oom.dotU (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000001) (Int.negSucc 58) (Int.negSucc 0) qq67
                                       have qq69 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                       have qq70 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq69
                                       have qq71 := Oom.fuse_pos _ _ _ _ _ _ qq68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq70
                                       have qq74 := fun (qq72 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V M) (Oom.dot (Int.negSucc 0) (Oom.V (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                         Oom.Laws.V_le _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq72)
                                       have qq75 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                       have qq76 := Oom.fuse_left _ _ _ _ _ _ qq75 (Oom.V 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                       have qq77 := Oom.fuse_cancel _ _ _ _ _ _ qq76 (Oom.V (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq78 := Oom.fuse_both _ _ _ _ _ _ qq77 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                       have qq79 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq80 := Oom.fuse_both _ _ _ _ _ _ qq79 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
                                       have qq81 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 2) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 2)))
                                       have qq82 := Oom.fuse_pos _ _ _ _ _ _ qq80 rfl rfl rfl true _ Oom.miss_zero qq81
                                       have qq83 := Oom.fuse_neg _ _ _ _ _ _ qq78 rfl rfl rfl false false qq82
                                       have qq84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 999999999999999999)
                                         (Oom.V 2) Oom.dotZ)))) _ (@Oom.Laws.V_mul_r_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) qq83
                                       have qq85 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq86 := Oom.fuse_both _ _ _ _ _ _ qq85 Oom.dotU (Int.ofNat 2000000000000000000) (Int.negSucc 1999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq87 := Oom.fuse_pos _ _ _ _ _ _ qq86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq84)
                                       have qq88 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq89 := Oom.fuse_cancel _ _ _ _ _ _ qq88 (Oom.V M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq90 := Oom.fuse_both _ _ _ _ _ _ qq89 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2000000000000000000) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                       have qq91 := Oom.fuse_neg _ _ _ _ _ _ qq90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq87
                                       have qq92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq74 qq91)
                                       have qq93 := Oom.fuse_pos _ _ _ _ _ _ qq64 rfl rfl rfl true _ qq71 qq92
                                       have qq96 := fun (qq94 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L M) (Oom.dot (Int.negSucc 0) (Oom.L (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                         Oom.Laws.L_leRow _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq94)
                                       have qq97 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq98 := Oom.fuse_left _ _ _ _ _ _ qq97 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq99 := Oom.fuse_cancel _ _ _ _ _ _ qq98 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq100 := Oom.fuse_both _ _ _ _ _ _ qq99 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                       have qq101 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq102 := Oom.fuse_left _ _ _ _ _ _ qq101 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq103 := Oom.fuse_cancel _ _ _ _ _ _ qq102 (Oom.L (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq104 := Oom.fuse_both _ _ _ _ _ _ qq103 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                       have qq105 := Oom.fuse_neg _ _ _ _ _ _ qq104 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq15 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                         (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1
                                         (@Eq.refl Bool true))))
                                       have qq106 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                       have qq107 := Oom.fuse_cancel _ _ _ _ _ _ qq106 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq108 := Oom.fuse_both _ _ _ _ _ _ qq107 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq109 := Oom.fuse_pos _ _ _ _ _ _ qq108 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                                       have qq110 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                                         (shield 1000000000000000000)) Oom.dotZ)))) _ qq109
                                       have qq111 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                       have qq112 := Oom.fuse_cancel _ _ _ _ _ _ qq111 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq113 := Oom.fuse_both _ _ _ _ _ _ qq112 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                       have qq114 := Oom.fuse_pos _ _ _ _ _ _ qq113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq70
                                       have qq115 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L
                                         (shield 1000000000000000000)) Oom.dotZ)))) _ qq114
                                       have qq116 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot
                                         (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (Oom.Miss false (Oom.dot
                                         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) _ (@Oom.Laws.L_mulRow_lo _ _ _ rfl) qq105 qq110 qq115
                                       have qq117 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq118 := Oom.fuse_cancel _ _ _ _ _ _ qq117 (Oom.L (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq119 := Oom.fuse_both _ _ _ _ _ _ qq118 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq120 := Oom.fuse_pos _ _ _ _ _ _ qq119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq116)
                                       have qq121 := Oom.fuse_neg _ _ _ _ _ _ qq100 rfl rfl rfl false false qq120
                                       have qq122 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq96 qq121)
                                       have qq123 := Oom.fuse_pos _ _ _ _ _ _ qq59 rfl rfl rfl true _ qq93 qq122
                                       let qq125 := Oom.V (shield 1000000000000000000 * R)
                                       have qq127 := fun (qq124 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V dS) (Oom.dot (Int.negSucc 0) qq125 Oom.dotZ)))) => Oom.Laws.V_le _ _ hc
                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq125 _ _ _ rfl) qq124)
                                       have qq128 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                       have qq129 := Oom.fuse_left _ _ _ _ _ _ qq128 qq125 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq130 := Oom.fuse_cancel _ _ _ _ _ _ qq129 (Oom.V dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq131 := Oom.fuse_both _ _ _ _ _ _ qq130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq132 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R)) _ (shield_eq 1000000000000000000)
                                       have qq133 := Oom.fuse_right _ _ _ _ _ _ qq75 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                       have qq134 := Oom.fuse_left _ _ _ _ _ _ qq133 (Oom.V R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                       have qq135 := Oom.fuse_cancel _ _ _ _ _ _ qq134 qq125 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq136 := Oom.fuse_both _ _ _ _ _ _ qq135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       let qq138 := Oom.V (shield 1000000000000000000 * R0)
                                       have qq140 := fun (qq137 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R) (Oom.dot (Int.negSucc 0) qq138 Oom.dotZ)))) => Oom.Laws.V_le _ _ hb
                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq138 _ _ _ rfl) qq137)
                                       have qq141 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                       have qq142 := Oom.fuse_left _ _ _ _ _ _ qq141 qq138 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq143 := Oom.fuse_cancel _ _ _ _ _ _ qq142 (Oom.V R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq144 := Oom.fuse_both _ _ _ _ _ _ qq143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq145 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R0)) _ (shield_eq 1000000000000000000)
                                       have qq146 := Oom.fuse_right _ _ _ _ _ _ qq75 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                       have qq147 := Oom.fuse_left _ _ _ _ _ _ qq146 (Oom.V R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                       have qq148 := Oom.fuse_cancel _ _ _ _ _ _ qq147 qq138 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq149 := Oom.fuse_both _ _ _ _ _ _ qq148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq152 := fun (qq150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * M)) Oom.dotZ)))) =>
                                         Oom.Laws.V_le _ _ ha (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq150)
                                       have qq153 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V M) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                       have qq154 := Oom.fuse_left _ _ _ _ _ _ qq153 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq155 := Oom.fuse_cancel _ _ _ _ _ _ qq154 (Oom.V R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq156 := Oom.fuse_both _ _ _ _ _ _ qq155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq157 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V M) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                       have qq158 := Oom.fuse_cancel _ _ _ _ _ _ qq157 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq159 := Oom.fuse_both _ _ _ _ _ _ qq158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq160 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * M)) _ (shield_eq 1000000000000000000)
                                       have qq161 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * M)) (Oom.dot (Int.negSucc 999999999999999999)
                                         (Oom.V M) Oom.dotZ))) qq160
                                       have qq162 := Oom.fuse_pos _ _ _ _ _ _ qq159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq161
                                       have qq163 := Oom.fuse_neg _ _ _ _ _ _ qq156 rfl rfl rfl false false qq162
                                       have qq164 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq152 qq163)
                                       have qq165 := Oom.fuse_cancel _ _ _ _ _ _ qq157 (Oom.V R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq166 := Oom.fuse_both _ _ _ _ _ _ qq165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq167 := Oom.fuse_pos _ _ _ _ _ _ qq166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq164
                                       have qq168 := Oom.fuse_neg _ _ _ _ _ _ qq149 rfl rfl rfl false false qq167
                                       have qq169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq138 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V R0) Oom.dotZ)))) _ qq145 qq168
                                       have qq170 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V M) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                       have qq171 := Oom.fuse_cancel _ _ _ _ _ _ qq170 qq138 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq172 := Oom.fuse_both _ _ _ _ _ _ qq171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq173 := Oom.fuse_pos _ _ _ _ _ _ qq172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq169)
                                       have qq174 := Oom.fuse_neg _ _ _ _ _ _ qq144 rfl rfl rfl false false qq173
                                       have qq175 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq140 qq174)
                                       have qq176 := Oom.fuse_cancel _ _ _ _ _ _ qq170 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq177 := Oom.fuse_both _ _ _ _ _ _ qq176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq178 := Oom.fuse_pos _ _ _ _ _ _ qq177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq175
                                       have qq179 := Oom.fuse_neg _ _ _ _ _ _ qq136 rfl rfl rfl false false qq178
                                       have qq180 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq125 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V R) Oom.dotZ)))) _ qq132 qq179
                                       have qq181 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V M) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                       have qq182 := Oom.fuse_cancel _ _ _ _ _ _ qq181 qq125 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq183 := Oom.fuse_both _ _ _ _ _ _ qq182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq184 := Oom.fuse_pos _ _ _ _ _ _ qq183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq180)
                                       have qq185 := Oom.fuse_neg _ _ _ _ _ _ qq131 rfl rfl rfl false false qq184
                                       have qq186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq127 qq185)
                                       have qq187 := Oom.fuse_pos _ _ _ _ _ _ qq55 rfl rfl rfl true _ qq123 qq186
                                       have qq188 := Oom.fuse_cancel _ _ _ _ _ _ qq22 qq23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq189 := Oom.fuse_both _ _ _ _ _ _ qq188 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq190 := Oom.fuse_neg _ _ _ _ _ _ qq189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq187
                                       have qq191 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ qq30 qq51 qq190)
                                       have qq192 := Oom.fuse_cancel _ _ _ _ _ _ qq17 qq23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq193 := Oom.fuse_both _ _ _ _ _ _ qq192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq194 := Oom.fuse_pos _ _ _ _ _ _ qq193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq191
                                       have qq195 := Oom.fuse_neg _ _ _ _ _ _ qq26 rfl rfl rfl false false qq194
                                       have qq196 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L dp) (Oom.dot (Int.ofNat 1) qq23 Oom.dotZ)))) _ qq20 qq195
                                       have qq197 := Oom.fuse_pos _ _ _ _ _ _ qq19 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq196)
                                       have qq198 := Oom.fuse_neg _ _ _ _ _ _ qq14 rfl rfl rfl false false qq197
                                       have qq199 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq200 := Oom.fuse_right _ _ _ _ _ _ qq199 (Oom.L M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq201 := Oom.fuse_right _ _ _ _ _ _ qq200 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq202 := Oom.fuse_cancel _ _ _ _ _ _ qq201 qq3 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq203 := Oom.fuse_both _ _ _ _ _ _ qq202 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have qq204 := Oom.fuse_left _ _ _ _ _ _ qq15 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq205 := Oom.fuse_right _ _ _ _ _ _ qq204 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                       have qq206 := Oom.fuse_left _ _ _ _ _ _ qq205 (Oom.L M) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq207 := Oom.fuse_cancel _ _ _ _ _ _ qq206 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq208 := Oom.fuse_both _ _ _ _ _ _ qq207 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have qq209 := Oom.fuse_both _ _ _ _ _ _ qq106 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq210 := Oom.fuse_left _ _ _ _ _ _ qq209 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                                       have qq211 := Oom.fuse_cancel _ _ _ _ _ _ qq210 (Oom.L M) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq212 := Oom.fuse_both _ _ _ _ _ _ qq211 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                       have qq213 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                       have qq214 := Oom.fuse_left _ _ _ _ _ _ qq213 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq215 := Oom.fuse_cancel _ _ _ _ _ _ qq214 (Oom.V M) (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq216 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       have qq217 := Oom.fuse_both _ _ _ _ _ _ qq215 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000) qq216
                                       have qq218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000060)
                                       have qq219 := Oom.fuse_cancel _ _ _ _ _ _ qq218 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq220 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000059)
                                       have qq221 := Oom.fuse_both _ _ _ _ _ _ qq219 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 58) (Int.negSucc 0) qq220
                                       have qq222 := Oom.fuse_pos _ _ _ _ _ _ qq221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq70
                                       have qq223 := Oom.fuse_pos _ _ _ _ _ _ qq217 rfl rfl rfl true _ qq222 qq92
                                       have qq224 := Oom.fuse_pos _ _ _ _ _ _ qq212 rfl rfl rfl true _ qq223 qq122
                                       have qq225 := Oom.fuse_pos _ _ _ _ _ _ qq208 rfl rfl rfl true _ qq224 qq186
                                       have qq226 := Oom.fuse_neg _ _ _ _ _ _ qq203 rfl rfl rfl false false qq225
                                       have qq227 := Oom.fuse_left _ _ _ _ _ _ qq15 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq228 := Oom.fuse_left _ _ _ _ _ _ qq227 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq229 := Oom.fuse_both _ _ _ _ _ _ qq228 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq230 := Oom.fuse_cancel _ _ _ _ _ _ qq229 qq3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq231 := Oom.fuse_both _ _ _ _ _ _ qq230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq232 := Oom.fuse_right _ _ _ _ _ _ qq227 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                       have qq233 := Oom.fuse_left _ _ _ _ _ _ qq232 (Oom.L M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                       have qq234 := Oom.fuse_cancel _ _ _ _ _ _ qq233 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq235 := Oom.fuse_both _ _ _ _ _ _ qq234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq236 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                       have qq237 := Oom.fuse_left _ _ _ _ _ _ qq236 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                       have qq238 := Oom.fuse_cancel _ _ _ _ _ _ qq237 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq239 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999997999999999999999999)
                                       have qq240 := Oom.fuse_both _ _ _ _ _ _ qq238 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999997999999999999999999) qq239
                                       have qq241 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999999999999999999999997999999999999999940)
                                       have qq242 := Oom.fuse_cancel _ _ _ _ _ _ qq241 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq243 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999997999999999999999939)
                                       have qq244 := Oom.fuse_both _ _ _ _ _ _ qq242 Oom.dotU (Int.negSucc 1999999999999999999999999999999999999999999999999999997999999999999999999) (Int.ofNat 60) (Int.negSucc 0) qq243
                                       have qq245 := Oom.Laws.L_num_up _ _ (shield_eq 1000000000000000000) 60 rfl
                                       have qq246 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 60) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq245
                                       have qq247 := Oom.fuse_pos _ _ _ _ _ _ qq244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq246
                                       have qq248 := Oom.fuse_pos _ _ _ _ _ _ qq240 rfl rfl rfl true _ qq247 qq92
                                       have qq249 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq250 := Oom.fuse_left _ _ _ _ _ _ qq249 (Oom.L (2 ^ M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq251 := Oom.fuse_cancel _ _ _ _ _ _ qq250 (Oom.L M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq252 := Oom.fuse_both _ _ _ _ _ _ qq251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq253 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq254 := Oom.fuse_cancel _ _ _ _ _ _ qq253 (Oom.L (2 ^ M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq255 := Oom.fuse_both _ _ _ _ _ _ qq254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq256 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ M)) (Oom.dot (Int.ofNat 1) (Oom.V M) Oom.dotZ)) :) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                         (2 ^ M :)))
                                       have qq257 := Oom.fuse_pos _ _ _ _ _ _ qq255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq256
                                       have qq258 := Oom.fuse_neg _ _ _ _ _ _ qq252 rfl rfl rfl false false qq257
                                       have qq259 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L M) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ M)) Oom.dotZ))) :) _
                                         (Oom.Laws.L_leRow _ _ Mu) qq258
                                       have qq260 := Oom.fuse_both _ _ _ _ _ _ qq227 (Oom.V M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                         (Int.negSucc 999999999999999999999999999999999999999999999999999998) rfl
                                       have qq261 := Oom.fuse_cancel _ _ _ _ _ _ qq260 (Oom.L M) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq262 := Oom.fuse_both _ _ _ _ _ _ qq261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq263 := Oom.fuse_pos _ _ _ _ _ _ qq262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq248 (Oom.FM.Forward.toHolds _ _ qq259)
                                       have qq264 := Oom.fuse_pos _ _ _ _ _ _ qq235 rfl rfl rfl true _ qq263 qq186
                                       have qq268 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 1) (Int.ofNat 2) rfl
                                       have qq269 := Oom.fuse_left _ _ _ _ _ _ qq268 (Oom.L dJ) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq270 := Oom.fuse_cancel _ _ _ _ _ _ qq269 qq3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq271 := Oom.fuse_both _ _ _ _ _ _ qq270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq274 := fun (qq272 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L dJ) (Oom.dot (Int.negSucc 0) (Oom.L (S ^ 2)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                         (Oom.eq_le _ _ (@Eq.refl ℕ (S ^ 2 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq272)
                                       have qq275 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (S ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                       have qq276 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                       have qq277 := Oom.fuse_right _ _ _ _ _ _ qq276 (Oom.V dS) (Int.negSucc 1) (Int.ofNat 1) rfl
                                       have qq278 := Oom.fuse_left _ _ _ _ _ _ qq277 (Oom.L S) (Int.negSucc 1) (Int.negSucc 0) rfl
                                       have qq279 := Oom.fuse_cancel _ _ _ _ _ _ qq278 (Oom.L (S ^ 2) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq280 := Oom.fuse_both _ _ _ _ _ _ qq279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq283 := fun (qq281 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L S) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                         (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dS :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq281)
                                       have qq284 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq285 := Oom.fuse_left _ _ _ _ _ _ qq284 (Oom.L (2 ^ dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq286 := Oom.fuse_cancel _ _ _ _ _ _ qq285 (Oom.L S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq287 := Oom.fuse_both _ _ _ _ _ _ qq286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq288 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq289 := Oom.fuse_cancel _ _ _ _ _ _ qq288 (Oom.L (2 ^ dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq290 := Oom.fuse_both _ _ _ _ _ _ qq289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq291 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dS)) (Oom.dot (Int.negSucc 0) (Oom.V dS) Oom.dotZ)) :) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                         (2 ^ dS :)))
                                       have qq292 := Oom.fuse_pos _ _ _ _ _ _ qq290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq291
                                       have qq293 := Oom.fuse_neg _ _ _ _ _ _ qq287 rfl rfl rfl false false qq292
                                       have qq294 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq283 qq293)
                                       have qq295 := Oom.fuse_cancel _ _ _ _ _ _ qq288 (Oom.L S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq296 := Oom.fuse_both _ _ _ _ _ _ qq295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq297 := Oom.fuse_pos _ _ _ _ _ _ qq296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq294
                                       have qq298 := Oom.fuse_neg _ _ _ _ _ _ qq280 rfl rfl rfl false false qq297
                                       have qq299 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (S ^ 2)) (Oom.dot (Int.negSucc 1) (Oom.L S) Oom.dotZ))) :) _ qq275 qq298
                                       have qq300 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.V dS) (Int.ofNat 2) (Int.negSucc 1) rfl
                                       have qq301 := Oom.fuse_cancel _ _ _ _ _ _ qq300 (Oom.L (S ^ 2) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq302 := Oom.fuse_both _ _ _ _ _ _ qq301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq303 := Oom.fuse_pos _ _ _ _ _ _ qq302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq299)
                                       have qq304 := Oom.fuse_left _ _ _ _ _ _ qq268 (Oom.L (S ^ 2) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq305 := Oom.fuse_cancel _ _ _ _ _ _ qq304 (Oom.L dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq306 := Oom.fuse_both _ _ _ _ _ _ qq305 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq307 := Oom.fuse_neg _ _ _ _ _ _ qq306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq303
                                       have qq308 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq274 qq307)
                                       have qq309 := Oom.fuse_cancel _ _ _ _ _ _ qq300 (Oom.L dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq310 := Oom.fuse_both _ _ _ _ _ _ qq309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq311 := Oom.fuse_pos _ _ _ _ _ _ qq310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq308
                                       have qq312 := Oom.fuse_neg _ _ _ _ _ _ qq271 rfl rfl rfl true true qq311
                                       have qq315 := fun (qq1 : Nat.lt dJ (shield 1000000000000000000 * dp)) => have qq267 := (fun (qq265 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq3 (Oom.dot (Int.negSucc 0)
                                         (Oom.L dJ) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ qq3 _ _ rfl) qq265) :); have qq313 := (Oom.FM.Forward.toHolds _ _
                                         (Oom.FM.Forward.lift1 _ _ qq267 qq312) :); have qq314 := (Oom.fuse_pos _ _ _ _ _ _ qq231 rfl rfl rfl false _ qq264 qq313 :); (Oom.FM.Forward.lift2 _ _ _ qq7 qq198 qq226 qq314 :)
                                       exact Nat.le_of_not_gt qq315)
  have dT_lower : dT ≥ gap * dJ := by (set_option backward.isDefEq.respectTransparency false in
                                       let qq3 := Oom.L (shield 1000000000000000000 * dJ)
                                       have qq5 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * dJ))
                                       have qq7 := fun (qq2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 (Oom.dot (Int.ofNat 1) (Oom.L dJ) (Oom.dot (Int.ofNat 1) (Oom.L
                                         (shield 1000000000000000000)) Oom.dotZ))))) (qq4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 Oom.dotZ))) => And.left qq5 (@Oom.Order.restore _ _ _ _
                                         (@Oom.Order.ins _ qq3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq2) qq4
                                       have qq8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                       have qq9 := Oom.fuse_cancel _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq10 := Oom.fuse_right _ _ _ _ _ _ qq9 (Oom.V dS) (Int.ofNat 2) (Int.negSucc 1) rfl
                                       have qq11 := Oom.fuse_left _ _ _ _ _ _ qq10 (Oom.L dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                       have qq12 := Oom.fuse_cancel _ _ _ _ _ _ qq11 qq3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq13 := Oom.fuse_both _ _ _ _ _ _ qq12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                       have qq15 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.negSucc 1) (Int.ofNat 2) rfl
                                       have qq16 := Oom.fuse_cancel _ _ _ _ _ _ qq15 (Oom.L dJ) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq17 := Oom.fuse_both _ _ _ _ _ _ qq16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq18 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (S ^ 2 :)))
                                       have qq19 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.ofNat 2) (Int.negSucc 1) rfl
                                       let qq20 := Oom.L (S ^ 2)
                                       have qq21 := Oom.fuse_left _ _ _ _ _ _ qq19 qq20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq22 := Oom.fuse_cancel _ _ _ _ _ _ qq21 (Oom.L dJ) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq23 := Oom.fuse_both _ _ _ _ _ _ qq22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq24 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (S ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                       have qq25 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                       have qq26 := Oom.fuse_right _ _ _ _ _ _ qq25 (Oom.V dS) (Int.ofNat 2) (Int.negSucc 0) rfl
                                       have qq27 := Oom.fuse_left _ _ _ _ _ _ qq26 (Oom.L S) (Int.ofNat 2) (Int.ofNat 1) rfl
                                       have qq28 := Oom.fuse_cancel _ _ _ _ _ _ qq27 qq20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq29 := Oom.fuse_both _ _ _ _ _ _ qq28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq30 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dS :)))
                                       have qq31 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq32 := Oom.fuse_left _ _ _ _ _ _ qq31 (Oom.L (2 ^ dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq33 := Oom.fuse_cancel _ _ _ _ _ _ qq32 (Oom.L S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq34 := Oom.fuse_both _ _ _ _ _ _ qq33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq35 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq36 := Oom.fuse_cancel _ _ _ _ _ _ qq35 (Oom.L (2 ^ dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq37 := Oom.fuse_both _ _ _ _ _ _ qq36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq38 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ dS)) (Oom.dot (Int.ofNat 1) (Oom.V dS) Oom.dotZ)) :) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                         (2 ^ dS :)))
                                       have qq39 := Oom.fuse_pos _ _ _ _ _ _ qq37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq38
                                       have qq40 := Oom.fuse_neg _ _ _ _ _ _ qq34 rfl rfl rfl false false qq39
                                       have qq41 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dS)) Oom.dotZ))) :) _ qq30 qq40
                                       have qq42 := Oom.fuse_cancel _ _ _ _ _ _ qq35 (Oom.L S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq43 := Oom.fuse_both _ _ _ _ _ _ qq42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq44 := Oom.fuse_pos _ _ _ _ _ _ qq43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq41)
                                       have qq45 := Oom.fuse_neg _ _ _ _ _ _ qq29 rfl rfl rfl false false qq44
                                       have qq48 := fun (qq46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * R)) Oom.dotZ)))) =>
                                         Oom.Laws.V_le _ _ hc (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq46)
                                       have qq49 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R)) _ (shield_eq 1000000000000000000)
                                       have qq50 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                       have qq51 := Oom.fuse_left _ _ _ _ _ _ qq50 (Oom.V R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                       have qq52 := Oom.fuse_cancel _ _ _ _ _ _ qq51 (Oom.V (shield 1000000000000000000 * R)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq53 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                       have qq54 := Oom.fuse_both _ _ _ _ _ _ qq52 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                         (Int.ofNat 2000000000000000000000000000000000000000000000000000000) qq53
                                       have qq57 := fun (qq55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * R0)) Oom.dotZ)))) =>
                                         Oom.Laws.V_le _ _ hb (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq55)
                                       have qq58 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R0)) _ (shield_eq 1000000000000000000)
                                       have qq59 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq60 := Oom.fuse_both _ _ _ _ _ _ qq59 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                       have qq63 := fun (qq61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * M)) Oom.dotZ)))) =>
                                         Oom.Laws.V_le _ _ ha (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq61)
                                       have qq64 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * M)) _ (shield_eq 1000000000000000000)
                                       have qq65 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq66 := Oom.fuse_both _ _ _ _ _ _ qq65 Oom.dotU (Int.ofNat 2000000000000000000) (Int.negSucc 1999999999999999999) (Int.ofNat 0) rfl
                                       have qq69 := fun (qq67 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V M) (Oom.dot (Int.negSucc 0) (Oom.V (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                         Oom.Laws.V_le _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq67)
                                       have qq70 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq71 := Oom.fuse_both _ _ _ _ _ _ qq70 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
                                       have qq72 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 2) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 2)))
                                       have qq73 := Oom.fuse_pos _ _ _ _ _ _ qq71 rfl rfl rfl true _ Oom.miss_zero qq72
                                       have qq74 := Oom.fuse_left _ _ _ _ _ _ qq50 (Oom.V 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                       have qq75 := Oom.fuse_cancel _ _ _ _ _ _ qq74 (Oom.V (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq76 := Oom.fuse_both _ _ _ _ _ _ qq75 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                       have qq77 := Oom.fuse_neg _ _ _ _ _ _ qq76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq73
                                       have qq78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 999999999999999999)
                                         (Oom.V 2) Oom.dotZ)))) _ (@Oom.Laws.V_mul_r_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) qq77
                                       have qq79 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq80 := Oom.fuse_both _ _ _ _ _ _ qq79 Oom.dotU (Int.ofNat 2000000000000000000) (Int.negSucc 1999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq81 := Oom.fuse_pos _ _ _ _ _ _ qq80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq78)
                                       have qq82 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq83 := Oom.fuse_cancel _ _ _ _ _ _ qq82 (Oom.V M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq84 := Oom.fuse_both _ _ _ _ _ _ qq83 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2000000000000000000) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                       have qq85 := Oom.fuse_neg _ _ _ _ _ _ qq84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq81
                                       have qq86 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq69 qq85)
                                       have qq87 := Oom.fuse_pos _ _ _ _ _ _ qq66 rfl rfl rfl true _ Oom.miss_zero qq86
                                       have qq88 := Oom.fuse_left _ _ _ _ _ _ qq50 (Oom.V M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                       have qq89 := Oom.fuse_cancel _ _ _ _ _ _ qq88 (Oom.V (shield 1000000000000000000 * M)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq90 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000)
                                       have qq91 := Oom.fuse_both _ _ _ _ _ _ qq89 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 2000000000000000000) qq90
                                       have qq92 := Oom.fuse_neg _ _ _ _ _ _ qq91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq87
                                       have qq93 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * M)) (Oom.dot (Int.negSucc 999999999999999999)
                                         (Oom.V M) Oom.dotZ)))) _ qq64 qq92
                                       have qq94 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq95 := Oom.fuse_both _ _ _ _ _ _ qq94 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq96 := Oom.fuse_pos _ _ _ _ _ _ qq95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq93)
                                       have qq97 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq98 := Oom.fuse_cancel _ _ _ _ _ _ qq97 (Oom.V R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq99 := Oom.fuse_both _ _ _ _ _ _ qq98 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 2000000000000000000000000000000000000) qq90
                                       have qq100 := Oom.fuse_neg _ _ _ _ _ _ qq99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq96
                                       have qq101 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq63 qq100)
                                       have qq102 := Oom.fuse_pos _ _ _ _ _ _ qq60 rfl rfl rfl true _ Oom.miss_zero qq101
                                       have qq103 := Oom.fuse_left _ _ _ _ _ _ qq50 (Oom.V R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                       have qq104 := Oom.fuse_cancel _ _ _ _ _ _ qq103 (Oom.V (shield 1000000000000000000 * R0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq105 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000)
                                       have qq106 := Oom.fuse_both _ _ _ _ _ _ qq104 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 2000000000000000000000000000000000000) qq105
                                       have qq107 := Oom.fuse_neg _ _ _ _ _ _ qq106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq102
                                       have qq108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * R0)) (Oom.dot (Int.negSucc 999999999999999999)
                                         (Oom.V R0) Oom.dotZ)))) _ qq58 qq107
                                       have qq109 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq110 := Oom.fuse_both _ _ _ _ _ _ qq109 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                         (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq111 := Oom.fuse_pos _ _ _ _ _ _ qq110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq108)
                                       have qq112 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq113 := Oom.fuse_cancel _ _ _ _ _ _ qq112 (Oom.V R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq114 := Oom.fuse_both _ _ _ _ _ _ qq113 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                         (Int.ofNat 2000000000000000000000000000000000000000000000000000000) qq105
                                       have qq115 := Oom.fuse_neg _ _ _ _ _ _ qq114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq111
                                       have qq116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq57 qq115)
                                       have qq117 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq118 := Oom.fuse_both _ _ _ _ _ _ qq117 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                         (Int.ofNat 0) rfl
                                       have qq119 := Oom.fuse_pos _ _ _ _ _ _ qq118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq116
                                       have qq120 := Oom.fuse_neg _ _ _ _ _ _ qq54 rfl rfl rfl false false qq119
                                       have qq121 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * R)) (Oom.dot (Int.negSucc 999999999999999999)
                                         (Oom.V R) Oom.dotZ)))) _ qq49 qq120
                                       have qq122 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq123 := Oom.fuse_both _ _ _ _ _ _ qq122 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                         (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq124 := Oom.fuse_pos _ _ _ _ _ _ qq123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq121)
                                       have qq125 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq126 := Oom.fuse_cancel _ _ _ _ _ _ qq125 (Oom.V dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq127 := Oom.fuse_both _ _ _ _ _ _ qq126 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                         (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000) qq53
                                       have qq128 := Oom.fuse_neg _ _ _ _ _ _ qq127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq124
                                       have qq129 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq48 qq128)
                                       have qq130 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
                                       have qq131 := Oom.fuse_cancel _ _ _ _ _ _ qq130 (Oom.V dS) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq132 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                       have qq133 := Oom.fuse_both _ _ _ _ _ _ qq131 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) qq132
                                       have qq134 := Oom.fuse_pos _ _ _ _ _ _ qq133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq129
                                       have qq135 := Oom.fuse_cancel _ _ _ _ _ _ qq19 qq20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq136 := Oom.fuse_both _ _ _ _ _ _ qq135 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have qq137 := Oom.fuse_neg _ _ _ _ _ _ qq136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq134
                                       have qq138 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq20 (Oom.dot (Int.ofNat 2) (Oom.L S) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq20 Oom.dotZ))) _ qq24 qq45 qq137
                                       have qq139 := Oom.fuse_cancel _ _ _ _ _ _ qq15 qq20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq140 := Oom.fuse_both _ _ _ _ _ _ qq139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq141 := Oom.fuse_pos _ _ _ _ _ _ qq140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq138)
                                       have qq142 := Oom.fuse_neg _ _ _ _ _ _ qq23 rfl rfl rfl false false qq141
                                       have qq143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L dJ) (Oom.dot (Int.ofNat 1) qq20 Oom.dotZ)))) _ qq18 qq142
                                       have qq144 := Oom.fuse_pos _ _ _ _ _ _ qq17 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq143)
                                       have qq145 := Oom.fuse_neg _ _ _ _ _ _ qq13 rfl rfl rfl false false qq144
                                       have qq146 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq147 := Oom.fuse_right _ _ _ _ _ _ qq146 (Oom.V dS) (Int.ofNat 2) (Int.negSucc 1) rfl
                                       have qq148 := Oom.fuse_cancel _ _ _ _ _ _ qq147 qq3 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq149 := Oom.fuse_both _ _ _ _ _ _ qq148 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have qq150 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                       have qq151 := Oom.fuse_left _ _ _ _ _ _ qq150 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq152 := Oom.fuse_cancel _ _ _ _ _ _ qq151 (Oom.V dS) (Int.negSucc 1) (Int.ofNat 1) rfl
                                       have qq153 := Oom.fuse_both _ _ _ _ _ _ qq152 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000) qq132
                                       have qq154 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000060)
                                       have qq155 := Oom.fuse_cancel _ _ _ _ _ _ qq154 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq156 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059)
                                       have qq157 := Oom.fuse_both _ _ _ _ _ _ qq155 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 58) (Int.negSucc 0) qq156
                                       have qq158 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                       have qq159 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq158
                                       have qq160 := Oom.fuse_pos _ _ _ _ _ _ qq157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq159
                                       have qq161 := Oom.fuse_pos _ _ _ _ _ _ qq153 rfl rfl rfl true _ qq160 qq129
                                       have qq162 := Oom.fuse_neg _ _ _ _ _ _ qq149 rfl rfl rfl false false qq161
                                       have qq163 := Oom.fuse_left _ _ _ _ _ _ qq14 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq164 := Oom.fuse_both _ _ _ _ _ _ qq163 (Oom.V dS) (Int.ofNat 2) (Int.negSucc 3) (Int.negSucc 1) rfl
                                       have qq165 := Oom.fuse_cancel _ _ _ _ _ _ qq164 qq3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq166 := Oom.fuse_both _ _ _ _ _ _ qq165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq167 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3999999999999999999999999999999999999999999999999999999999999999999999940)
                                       have qq168 := Oom.fuse_cancel _ _ _ _ _ _ qq167 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq169 := @Eq.refl ℤ (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999939)
                                       have qq170 := Oom.fuse_both _ _ _ _ _ _ qq168 Oom.dotU (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 60) (Int.negSucc 0) qq169
                                       have qq171 := Oom.Laws.L_num_up _ _ (shield_eq 1000000000000000000) 60 rfl
                                       have qq172 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 60) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq171
                                       have qq173 := Oom.fuse_pos _ _ _ _ _ _ qq170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq172
                                       have qq174 := Oom.fuse_left _ _ _ _ _ _ qq150 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq175 := Oom.fuse_cancel _ _ _ _ _ _ qq174 (Oom.V dS) (Int.negSucc 1) (Int.ofNat 1) rfl
                                       have qq176 := @Eq.refl ℤ (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
                                       have qq177 := Oom.fuse_both _ _ _ _ _ _ qq175 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                         (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) qq176
                                       have qq178 := Oom.fuse_pos _ _ _ _ _ _ qq177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq173 qq129
                                       have qq182 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 3) (Int.ofNat 4) rfl
                                       have qq183 := Oom.fuse_left _ _ _ _ _ _ qq182 (Oom.L dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq184 := Oom.fuse_cancel _ _ _ _ _ _ qq183 qq3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq185 := Oom.fuse_both _ _ _ _ _ _ qq184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq188 := fun (qq186 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L dT) (Oom.dot (Int.negSucc 0) (Oom.L (S ^ 4)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                         (Oom.eq_le _ _ (@Eq.refl ℕ (S ^ 4 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq186)
                                       have qq189 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (S ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                       have qq190 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                       have qq191 := Oom.fuse_right _ _ _ _ _ _ qq190 (Oom.V dS) (Int.negSucc 3) (Int.ofNat 1) rfl
                                       have qq192 := Oom.fuse_left _ _ _ _ _ _ qq191 (Oom.L S) (Int.negSucc 3) (Int.negSucc 0) rfl
                                       have qq193 := Oom.fuse_cancel _ _ _ _ _ _ qq192 (Oom.L (S ^ 4) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq194 := Oom.fuse_both _ _ _ _ _ _ qq193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq197 := fun (qq195 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L S) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                         (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dS :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq195)
                                       have qq198 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq199 := Oom.fuse_left _ _ _ _ _ _ qq198 (Oom.L (2 ^ dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq200 := Oom.fuse_cancel _ _ _ _ _ _ qq199 (Oom.L S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq201 := Oom.fuse_both _ _ _ _ _ _ qq200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq202 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have qq203 := Oom.fuse_cancel _ _ _ _ _ _ qq202 (Oom.L (2 ^ dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq204 := Oom.fuse_both _ _ _ _ _ _ qq203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq205 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dS)) (Oom.dot (Int.negSucc 0) (Oom.V dS) Oom.dotZ)) :) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                         (2 ^ dS :)))
                                       have qq206 := Oom.fuse_pos _ _ _ _ _ _ qq204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq205
                                       have qq207 := Oom.fuse_neg _ _ _ _ _ _ qq201 rfl rfl rfl false false qq206
                                       have qq208 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq197 qq207)
                                       have qq209 := Oom.fuse_cancel _ _ _ _ _ _ qq202 (Oom.L S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq210 := Oom.fuse_both _ _ _ _ _ _ qq209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq211 := Oom.fuse_pos _ _ _ _ _ _ qq210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq208
                                       have qq212 := Oom.fuse_neg _ _ _ _ _ _ qq194 rfl rfl rfl false false qq211
                                       have qq213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (S ^ 4)) (Oom.dot (Int.negSucc 3) (Oom.L S) Oom.dotZ))) :) _ qq189 qq212
                                       have qq214 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.ofNat 4) (Int.negSucc 3) rfl
                                       have qq215 := Oom.fuse_cancel _ _ _ _ _ _ qq214 (Oom.L (S ^ 4) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq216 := Oom.fuse_both _ _ _ _ _ _ qq215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq217 := Oom.fuse_pos _ _ _ _ _ _ qq216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq213)
                                       have qq218 := Oom.fuse_left _ _ _ _ _ _ qq182 (Oom.L (S ^ 4) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have qq219 := Oom.fuse_cancel _ _ _ _ _ _ qq218 (Oom.L dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have qq220 := Oom.fuse_both _ _ _ _ _ _ qq219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have qq221 := Oom.fuse_neg _ _ _ _ _ _ qq220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq217
                                       have qq222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq188 qq221)
                                       have qq223 := Oom.fuse_cancel _ _ _ _ _ _ qq214 (Oom.L dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have qq224 := Oom.fuse_both _ _ _ _ _ _ qq223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have qq225 := Oom.fuse_pos _ _ _ _ _ _ qq224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq222
                                       have qq226 := Oom.fuse_neg _ _ _ _ _ _ qq185 rfl rfl rfl true true qq225
                                       have qq229 := fun (qq1 : Nat.lt dT (shield 1000000000000000000 * dJ)) => have qq181 := (fun (qq179 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq3 (Oom.dot (Int.negSucc 0)
                                         (Oom.L dT) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ qq3 _ _ rfl) qq179) :); have qq227 := (Oom.FM.Forward.toHolds _ _
                                         (Oom.FM.Forward.lift1 _ _ qq181 qq226) :); have qq228 := (Oom.fuse_pos _ _ _ _ _ _ qq166 rfl rfl rfl false _ qq178 qq227 :); (Oom.FM.Forward.lift2 _ _ _ qq7 qq145 qq162 qq228 :)
                                       exact Nat.le_of_not_gt qq229)
  have h_lower : h ≥ gap * dT := by (set_option backward.isDefEq.respectTransparency false in
                                     let qq3 := Oom.L (shield 1000000000000000000 * dT)
                                     have qq5 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * dT))
                                     have qq7 := fun (qq2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 (Oom.dot (Int.ofNat 1) (Oom.L dT) (Oom.dot (Int.ofNat 1) (Oom.L
                                       (shield 1000000000000000000)) Oom.dotZ))))) (qq4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq3 Oom.dotZ))) => And.left qq5 (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.ins _ qq3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq2) qq4
                                     have qq8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                     have qq9 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.ofNat 4) (Int.negSucc 3) rfl
                                     have qq10 := Oom.fuse_left _ _ _ _ _ _ qq9 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq11 := Oom.fuse_left _ _ _ _ _ _ qq10 (Oom.L dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq12 := Oom.fuse_cancel _ _ _ _ _ _ qq11 qq3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq13 := Oom.fuse_both _ _ _ _ _ _ qq12 Oom.dotU (Int.ofNat 0) (Int.ofNat 60) (Int.negSucc 59) rfl
                                     have qq14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                     have qq15 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.negSucc 3) (Int.ofNat 4) rfl
                                     have qq16 := Oom.fuse_left _ _ _ _ _ _ qq15 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq17 := Oom.fuse_cancel _ _ _ _ _ _ qq16 (Oom.L dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq18 := Oom.fuse_both _ _ _ _ _ _ qq17 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
                                     have qq19 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.L (shield 1000000000000000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq20 := Oom.fuse_both _ _ _ _ _ _ qq19 Oom.dotU (Int.negSucc 59) (Int.ofNat 60) (Int.ofNat 0) rfl
                                     have qq21 := Oom.Laws.L_num_up _ _ (shield_eq 1000000000000000000) 60 rfl
                                     have qq22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 60) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) qq21
                                     have qq23 := Oom.fuse_pos _ _ _ _ _ _ qq20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq22
                                     have qq24 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (S ^ 4 :)))
                                     have qq25 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (S ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                     have qq26 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                     have qq27 := Oom.fuse_right _ _ _ _ _ _ qq26 (Oom.V dS) (Int.ofNat 4) (Int.negSucc 0) rfl
                                     have qq28 := Oom.fuse_left _ _ _ _ _ _ qq27 (Oom.L S) (Int.ofNat 4) (Int.ofNat 1) rfl
                                     let qq29 := Oom.L (S ^ 4)
                                     have qq30 := Oom.fuse_cancel _ _ _ _ _ _ qq28 qq29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq31 := Oom.fuse_both _ _ _ _ _ _ qq30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq32 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dS :)))
                                     have qq33 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq34 := Oom.fuse_left _ _ _ _ _ _ qq33 (Oom.L (2 ^ dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq35 := Oom.fuse_cancel _ _ _ _ _ _ qq34 (Oom.L S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq36 := Oom.fuse_both _ _ _ _ _ _ qq35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq37 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq38 := Oom.fuse_cancel _ _ _ _ _ _ qq37 (Oom.L (2 ^ dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq39 := Oom.fuse_both _ _ _ _ _ _ qq38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq40 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ dS)) (Oom.dot (Int.ofNat 1) (Oom.V dS) Oom.dotZ)) :) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                       (2 ^ dS :)))
                                     have qq41 := Oom.fuse_pos _ _ _ _ _ _ qq39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq40
                                     have qq42 := Oom.fuse_neg _ _ _ _ _ _ qq36 rfl rfl rfl false false qq41
                                     have qq43 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dS)) Oom.dotZ))) :) _ qq32 qq42
                                     have qq44 := Oom.fuse_cancel _ _ _ _ _ _ qq37 (Oom.L S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq45 := Oom.fuse_both _ _ _ _ _ _ qq44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq46 := Oom.fuse_pos _ _ _ _ _ _ qq45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq43)
                                     have qq47 := Oom.fuse_neg _ _ _ _ _ _ qq31 rfl rfl rfl false false qq46
                                     have qq50 := fun (qq48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * R)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ hc (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq48)
                                     have qq51 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R)) _ (shield_eq 1000000000000000000)
                                     have qq52 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                     have qq53 := Oom.fuse_left _ _ _ _ _ _ qq52 (Oom.V R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have qq54 := Oom.fuse_cancel _ _ _ _ _ _ qq53 (Oom.V (shield 1000000000000000000 * R)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq55 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have qq56 := Oom.fuse_both _ _ _ _ _ _ qq54 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 2000000000000000000000000000000000000000000000000000000) qq55
                                     have qq59 := fun (qq57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * R0)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ hb (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq57)
                                     have qq60 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * R0)) _ (shield_eq 1000000000000000000)
                                     have qq61 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq62 := Oom.fuse_both _ _ _ _ _ _ qq61 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have qq65 := fun (qq63 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * M)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ ha (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq63)
                                     have qq66 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * M)) _ (shield_eq 1000000000000000000)
                                     have qq67 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq68 := Oom.fuse_both _ _ _ _ _ _ qq67 Oom.dotU (Int.ofNat 2000000000000000000) (Int.negSucc 1999999999999999999) (Int.ofNat 0) rfl
                                     have qq71 := fun (qq69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V M) (Oom.dot (Int.negSucc 0) (Oom.V (2 * shield 1000000000000000000)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ hm (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq69)
                                     have qq72 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq73 := Oom.fuse_both _ _ _ _ _ _ qq72 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
                                     have qq74 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 2) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 2)))
                                     have qq75 := Oom.fuse_pos _ _ _ _ _ _ qq73 rfl rfl rfl true _ Oom.miss_zero qq74
                                     have qq76 := Oom.fuse_left _ _ _ _ _ _ qq52 (Oom.V 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have qq77 := Oom.fuse_cancel _ _ _ _ _ _ qq76 (Oom.V (2 * shield 1000000000000000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq78 := Oom.fuse_both _ _ _ _ _ _ qq77 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                     have qq79 := Oom.fuse_neg _ _ _ _ _ _ qq78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq75
                                     have qq80 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (2 * shield 1000000000000000000)) (Oom.dot (Int.negSucc 999999999999999999)
                                       (Oom.V 2) Oom.dotZ)))) _ (@Oom.Laws.V_mul_r_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) qq79
                                     have qq81 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq82 := Oom.fuse_both _ _ _ _ _ _ qq81 Oom.dotU (Int.ofNat 2000000000000000000) (Int.negSucc 1999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq83 := Oom.fuse_pos _ _ _ _ _ _ qq82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq80)
                                     have qq84 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (2 * shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq85 := Oom.fuse_cancel _ _ _ _ _ _ qq84 (Oom.V M) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq86 := Oom.fuse_both _ _ _ _ _ _ qq85 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999) (Int.ofNat 2000000000000000000) (@Eq.refl ℤ (Int.ofNat 2000000000000000000))
                                     have qq87 := Oom.fuse_neg _ _ _ _ _ _ qq86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq83
                                     have qq88 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq71 qq87)
                                     have qq89 := Oom.fuse_pos _ _ _ _ _ _ qq68 rfl rfl rfl true _ Oom.miss_zero qq88
                                     have qq90 := Oom.fuse_left _ _ _ _ _ _ qq52 (Oom.V M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have qq91 := Oom.fuse_cancel _ _ _ _ _ _ qq90 (Oom.V (shield 1000000000000000000 * M)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq92 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000)
                                     have qq93 := Oom.fuse_both _ _ _ _ _ _ qq91 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 2000000000000000000) qq92
                                     have qq94 := Oom.fuse_neg _ _ _ _ _ _ qq93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq89
                                     have qq95 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * M)) (Oom.dot (Int.negSucc 999999999999999999)
                                       (Oom.V M) Oom.dotZ)))) _ qq66 qq94
                                     have qq96 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq97 := Oom.fuse_both _ _ _ _ _ _ qq96 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq98 := Oom.fuse_pos _ _ _ _ _ _ qq97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq95)
                                     have qq99 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq100 := Oom.fuse_cancel _ _ _ _ _ _ qq99 (Oom.V R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq101 := Oom.fuse_both _ _ _ _ _ _ qq100 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 2000000000000000000000000000000000000) qq92
                                     have qq102 := Oom.fuse_neg _ _ _ _ _ _ qq101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq98
                                     have qq103 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq65 qq102)
                                     have qq104 := Oom.fuse_pos _ _ _ _ _ _ qq62 rfl rfl rfl true _ Oom.miss_zero qq103
                                     have qq105 := Oom.fuse_left _ _ _ _ _ _ qq52 (Oom.V R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have qq106 := Oom.fuse_cancel _ _ _ _ _ _ qq105 (Oom.V (shield 1000000000000000000 * R0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq107 := @Eq.refl ℤ (Int.ofNat 2000000000000000000000000000000000000000000000000000000)
                                     have qq108 := Oom.fuse_both _ _ _ _ _ _ qq106 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 2000000000000000000000000000000000000) qq107
                                     have qq109 := Oom.fuse_neg _ _ _ _ _ _ qq108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq104
                                     have qq110 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * R0)) (Oom.dot (Int.negSucc 999999999999999999)
                                       (Oom.V R0) Oom.dotZ)))) _ qq60 qq109
                                     have qq111 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq112 := Oom.fuse_both _ _ _ _ _ _ qq111 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq113 := Oom.fuse_pos _ _ _ _ _ _ qq112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq110)
                                     have qq114 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq115 := Oom.fuse_cancel _ _ _ _ _ _ qq114 (Oom.V R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq116 := Oom.fuse_both _ _ _ _ _ _ qq115 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 2000000000000000000000000000000000000000000000000000000) qq107
                                     have qq117 := Oom.fuse_neg _ _ _ _ _ _ qq116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq113
                                     have qq118 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq59 qq117)
                                     have qq119 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq120 := Oom.fuse_both _ _ _ _ _ _ qq119 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.negSucc 1999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 0) rfl
                                     have qq121 := Oom.fuse_pos _ _ _ _ _ _ qq120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq118
                                     have qq122 := Oom.fuse_neg _ _ _ _ _ _ qq56 rfl rfl rfl false false qq121
                                     have qq123 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * R)) (Oom.dot (Int.negSucc 999999999999999999)
                                       (Oom.V R) Oom.dotZ)))) _ qq51 qq122
                                     have qq124 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V (shield 1000000000000000000 * R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq125 := Oom.fuse_both _ _ _ _ _ _ qq124 Oom.dotU (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq126 := Oom.fuse_pos _ _ _ _ _ _ qq125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq123)
                                     have qq127 := Oom.fuse_left _ _ _ _ _ _ qq8 (Oom.V (shield 1000000000000000000 * R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq128 := Oom.fuse_cancel _ _ _ _ _ _ qq127 (Oom.V dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq129 := Oom.fuse_both _ _ _ _ _ _ qq128 Oom.dotU (Int.ofNat 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000) qq55
                                     have qq130 := Oom.fuse_neg _ _ _ _ _ _ qq129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq126
                                     have qq131 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq50 qq130)
                                     have qq132 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 8000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have qq133 := Oom.fuse_cancel _ _ _ _ _ _ qq132 (Oom.V dS) (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq134 := @Eq.refl ℤ (Int.negSucc 8000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have qq135 := Oom.fuse_both _ _ _ _ _ _ qq133 Oom.dotU (Int.negSucc 0) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) qq134
                                     have qq136 := Oom.fuse_pos _ _ _ _ _ _ qq135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq131
                                     have qq137 := Oom.fuse_cancel _ _ _ _ _ _ qq9 qq29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq138 := Oom.fuse_both _ _ _ _ _ _ qq137 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have qq139 := Oom.fuse_neg _ _ _ _ _ _ qq138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq136
                                     have qq140 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq29 (Oom.dot (Int.ofNat 4) (Oom.L S) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq29 Oom.dotZ))) _ qq25 qq47 qq139
                                     have qq141 := Oom.fuse_cancel _ _ _ _ _ _ qq15 qq29 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have qq142 := Oom.fuse_both _ _ _ _ _ _ qq141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq143 := Oom.fuse_pos _ _ _ _ _ _ qq142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq140)
                                     have qq144 := Oom.fuse_left _ _ _ _ _ _ qq9 qq29 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have qq145 := Oom.fuse_cancel _ _ _ _ _ _ qq144 (Oom.L dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq146 := Oom.fuse_both _ _ _ _ _ _ qq145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq147 := Oom.fuse_neg _ _ _ _ _ _ qq146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq143
                                     have qq148 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L dT) (Oom.dot (Int.ofNat 1) qq29 Oom.dotZ)))) _ qq24 qq147
                                     have qq149 := Oom.fuse_pos _ _ _ _ _ _ qq18 rfl rfl rfl true _ qq23 (Oom.FM.Forward.toHolds _ _ qq148)
                                     have qq150 := Oom.fuse_neg _ _ _ _ _ _ qq13 rfl rfl rfl false false qq149
                                     have qq151 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 8000000000000000000000000000000000000000000000000000000000000000000000061)
                                     have qq152 := Oom.fuse_cancel _ _ _ _ _ _ qq151 (Oom.V dS) (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq153 := @Eq.refl ℤ (Int.negSucc 8000000000000000000000000000000000000000000000000000000000000000000000060)
                                     have qq154 := Oom.fuse_both _ _ _ _ _ _ qq152 Oom.dotU (Int.negSucc 60) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) qq153
                                     have qq155 := Oom.fuse_pos _ _ _ _ _ _ qq154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq131
                                     have qq156 := Oom.fuse_cancel _ _ _ _ _ _ qq9 qq3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq157 := Oom.fuse_both _ _ _ _ _ _ qq156 Oom.dotU (Int.negSucc 0) (Int.ofNat 60) (Int.negSucc 60) rfl
                                     have qq158 := Oom.fuse_neg _ _ _ _ _ _ qq157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq155
                                     have qq159 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
                                     have qq160 := Oom.fuse_both _ _ _ _ _ _ qq159 (Oom.V dS) (Int.ofNat 4) (Int.negSucc 9999999999999999999999999999999999999999) (Int.negSucc 833333333333333333333333333333333333332) rfl
                                     have qq161 := Oom.fuse_cancel _ _ _ _ _ _ qq160 qq3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq162 := Oom.fuse_both _ _ _ _ _ _ qq161 Oom.dotU (Int.ofNat 60) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 60))
                                     have qq163 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 833333333333333333333333333333333333333)
                                       (Int.ofNat 1666666666666666666666666666666666666665999999999999999999999999999999999999999999999999999999999999999999999995)
                                     have qq164 := Oom.fuse_cancel _ _ _ _ _ _ qq163 (Oom.V dS) (Int.negSucc 833333333333333333333333333333333333332) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq165 := @Eq.refl ℤ (Int.negSucc 1666666666666666666666666666666666666665999999999999999999999999999999999999999999999999999999999999999999999994)
                                     have qq166 := Oom.fuse_both _ _ _ _ _ _ qq164 Oom.dotU (Int.ofNat 5) (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) qq165
                                     have qq167 := Oom.fuse_pos _ _ _ _ _ _ qq166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq131
                                     have qq171 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 10000000000000000000000000000000000000000) rfl
                                     have qq172 := Oom.fuse_left _ _ _ _ _ _ qq171 (Oom.L h) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq173 := Oom.fuse_cancel _ _ _ _ _ _ qq172 qq3 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq174 := Oom.fuse_both _ _ _ _ _ _ qq173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let qq176 := Oom.L (p ^ shield 10000)
                                     have qq178 := fun (qq175 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L h) (Oom.dot (Int.negSucc 0) qq176 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ
                                       (p ^ shield 10000 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq176 _ _ _ rfl) qq175)
                                     have qq179 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                     have qq180 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                     have qq181 := Oom.fuse_right _ _ _ _ _ _ qq180 (Oom.V dS) (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                     have qq182 := Oom.fuse_left _ _ _ _ _ _ qq181 (Oom.L p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                                     have qq183 := Oom.fuse_cancel _ _ _ _ _ _ qq182 qq176 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq184 := Oom.fuse_both _ _ _ _ _ _ qq183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq187 := fun (qq185 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                       (Oom.eq_le _ _ (@Eq.refl ℕ (2 ^ dp :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq185)
                                     have qq188 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                     have qq189 := Oom.fuse_left _ _ _ _ _ _ qq188 (Oom.L (2 ^ dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq190 := Oom.fuse_cancel _ _ _ _ _ _ qq189 (Oom.L p) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq191 := Oom.fuse_both _ _ _ _ _ _ qq190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let qq193 := Oom.V (shield 1000000000000000000 * S)
                                     have qq195 := fun (qq192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V dp) (Oom.dot (Int.negSucc 0) qq193 Oom.dotZ)))) => Oom.Laws.V_le _ _ dp_lower
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq193 _ _ _ rfl) qq192)
                                     have qq196 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * S)) _ (shield_eq 1000000000000000000)
                                     have qq197 := Oom.fuse_right _ _ _ _ _ _ qq52 (Oom.V dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have qq198 := Oom.fuse_left _ _ _ _ _ _ qq197 (Oom.V S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have qq199 := Oom.fuse_cancel _ _ _ _ _ _ qq198 qq193 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq200 := Oom.fuse_both _ _ _ _ _ _ qq199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq203 := fun (qq201 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V S) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * dS)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ S_lower (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq201)
                                     have qq204 := Oom.fuse_right _ _ _ _ _ _ qq8 (Oom.V dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have qq205 := Oom.fuse_left _ _ _ _ _ _ qq204 (Oom.V (shield 1000000000000000000 * dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq206 := Oom.fuse_cancel _ _ _ _ _ _ qq205 (Oom.V S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq207 := Oom.fuse_both _ _ _ _ _ _ qq206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq208 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                     have qq209 := Oom.fuse_cancel _ _ _ _ _ _ qq208 (Oom.V (shield 1000000000000000000 * dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq210 := Oom.fuse_both _ _ _ _ _ _ qq209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq211 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 1000000000000000000 * dS)) _ (shield_eq 1000000000000000000)
                                     have qq212 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * dS)) (Oom.dot (Int.negSucc 999999999999999999)
                                       (Oom.V dS) Oom.dotZ))) qq211
                                     have qq213 := Oom.fuse_pos _ _ _ _ _ _ qq210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq212
                                     have qq214 := Oom.fuse_neg _ _ _ _ _ _ qq207 rfl rfl rfl false false qq213
                                     have qq215 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq203 qq214)
                                     have qq216 := Oom.fuse_cancel _ _ _ _ _ _ qq208 (Oom.V S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq217 := Oom.fuse_both _ _ _ _ _ _ qq216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have qq218 := Oom.fuse_pos _ _ _ _ _ _ qq217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq215
                                     have qq219 := Oom.fuse_neg _ _ _ _ _ _ qq200 rfl rfl rfl false false qq218
                                     have qq220 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq193 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V S) Oom.dotZ)))) _ qq196 qq219
                                     have qq221 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                     have qq222 := Oom.fuse_cancel _ _ _ _ _ _ qq221 qq193 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq223 := Oom.fuse_both _ _ _ _ _ _ qq222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq224 := Oom.fuse_pos _ _ _ _ _ _ qq223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq220)
                                     have qq225 := Oom.fuse_left _ _ _ _ _ _ qq188 qq193 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq226 := Oom.fuse_cancel _ _ _ _ _ _ qq225 (Oom.V dp) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq227 := Oom.fuse_both _ _ _ _ _ _ qq226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq228 := Oom.fuse_neg _ _ _ _ _ _ qq227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq224
                                     have qq229 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq195 qq228)
                                     have qq230 := Oom.fuse_cancel _ _ _ _ _ _ qq221 (Oom.V dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq231 := Oom.fuse_both _ _ _ _ _ _ qq230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq232 := Oom.fuse_pos _ _ _ _ _ _ qq231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq229
                                     have qq233 := Oom.fuse_left _ _ _ _ _ _ qq188 (Oom.V dp) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq234 := Oom.fuse_cancel _ _ _ _ _ _ qq233 (Oom.L (2 ^ dp) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq235 := Oom.fuse_both _ _ _ _ _ _ qq234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq236 := Oom.fuse_neg _ _ _ _ _ _ qq235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq232
                                     have qq237 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ dp)) (Oom.dot (Int.negSucc 0) (Oom.V dp) Oom.dotZ))) :) _ (Oom.Laws.L_powTwo_lo _ _
                                       (@Eq.refl ℕ (2 ^ dp :))) qq236
                                     have qq238 := Oom.fuse_cancel _ _ _ _ _ _ qq221 (Oom.L (2 ^ dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq239 := Oom.fuse_both _ _ _ _ _ _ qq238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq240 := Oom.fuse_pos _ _ _ _ _ _ qq239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq237)
                                     have qq241 := Oom.fuse_neg _ _ _ _ _ _ qq191 rfl rfl rfl false false qq240
                                     have qq242 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq187 qq241)
                                     have qq243 := Oom.fuse_cancel _ _ _ _ _ _ qq221 (Oom.L p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq244 := Oom.fuse_both _ _ _ _ _ _ qq243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq245 := Oom.fuse_pos _ _ _ _ _ _ qq244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq242
                                     have qq246 := Oom.fuse_neg _ _ _ _ _ _ qq184 rfl rfl rfl false false qq245
                                     have qq247 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq176 (Oom.dot (Int.negSucc 9999) (Oom.L p) Oom.dotZ)))) _ qq179 qq246
                                     have qq248 := Oom.fuse_cancel _ _ _ _ _ _ qq14 (Oom.V dS) (Int.ofNat 10000000000000000000000000000000000000000) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                     have qq249 := Oom.fuse_cancel _ _ _ _ _ _ qq248 qq176 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq250 := Oom.fuse_both _ _ _ _ _ _ qq249 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq251 := Oom.fuse_pos _ _ _ _ _ _ qq250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq247)
                                     have qq252 := Oom.fuse_left _ _ _ _ _ _ qq171 qq176 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have qq253 := Oom.fuse_cancel _ _ _ _ _ _ qq252 (Oom.L h) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq254 := Oom.fuse_both _ _ _ _ _ _ qq253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq255 := Oom.fuse_neg _ _ _ _ _ _ qq254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq251
                                     have qq256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq178 qq255)
                                     have qq257 := Oom.fuse_cancel _ _ _ _ _ _ qq248 (Oom.L h) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have qq258 := Oom.fuse_both _ _ _ _ _ _ qq257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have qq259 := Oom.fuse_pos _ _ _ _ _ _ qq258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq256
                                     have qq260 := Oom.fuse_neg _ _ _ _ _ _ qq174 rfl rfl rfl true true qq259
                                     have qq263 := fun (qq1 : Nat.lt h (shield 1000000000000000000 * dT)) => have qq170 := (fun (qq168 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq3 (Oom.dot (Int.negSucc 0)
                                       (Oom.L h) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ qq3 _ _ rfl) qq168) :); have qq261 := (Oom.FM.Forward.toHolds _ _
                                       (Oom.FM.Forward.lift1 _ _ qq170 qq260) :); have qq262 := (Oom.fuse_pos _ _ _ _ _ _ qq162 rfl rfl rfl false _ qq167 qq261 :); (Oom.FM.Forward.lift2 _ _ _ qq7 qq150 qq158 qq262 :)
                                     exact Nat.le_of_not_gt qq263)
  let c : Scale := {
    k, M, R0, R, dS, S, dp, dJ, dH, dT, r0, r, s, p, J, H, T, h, P, E, q
    k_upper := hk
    k_lower := kpos
    M_lower := hm'
    R0_lower := ha
    R_lower := hb
    dS_lower := hc
    S_eq := rfl
    S_lower
    dp_eq := rfl
    dp_lower
    dJ_eq := rfl
    dJ_lower
    dH_eq := rfl
    dT_eq := rfl
    dT_lower
    r0_eq := rfl
    r_eq := rfl
    s_eq := rfl
    p_eq := rfl
    J_eq := rfl
    H_eq := rfl
    T_eq := rfl
    h_eq := rfl
    h_lower
    P_eq := rfl
    E_eq := rfl
    q_eq := rfl
  }
  exact ⟨c, rfl, hQ c rfl rfl rfl rfl rfl⟩

end Large

end Scale
end OAI.NumberTheory.HeckeWeil.Flats
